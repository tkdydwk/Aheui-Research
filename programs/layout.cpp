// 배치 찾기: 흐름도를 정해진 모양의 격자에 놓는 방법이 있는지 빠짐없이 살핀다
//   한 글자가 같은 명령의 여러 노드를 겸하기, 노드 복제, 길 안내용 글자(아), 쓰지 않는 글자(?)를 모두 허용한다
// 빌드: g++ -O3 -march=native -std=c++20 -o layout layout.cpp
// 사용: ./layout 코드.aheui 8,7,8        그 코드의 흐름도를 8글자, 7글자, 8글자짜리 세 줄에 놓는다
//       ./layout 코드.aheui all 1 22     한 줄 22글자, 곧 줄 수와 글자 수가 정해진 모든 모양을 살핀다
//       ./layout selftest 1 500          무작위 격자 500개에서 흐름도를 뽑아 같은 모양에서 다시 찾는지 시험한다 (씨앗 1)
#include "flowchart.hpp"
using namespace std; using u32 = uint32_t;

// 상태의 방향 e = 방향 * 2 + (걸음 - 1). 방향은 0 오른쪽, 1 아래, 2 왼쪽, 3 위이고 반대 방향은 e ^ 4다
const int VOWELS[12] = {0, 2, 13, 17, 4, 6, 8, 12, 1, 18, 20, 19};      // ㅏ ㅑ ㅜ ㅠ ㅓ ㅕ ㅗ ㅛ ㅐ ㅡ ㅣ ㅢ
const int FREE = -1, NOP = 11 * 28, HLT = chart::HALT;                  // 비어 있는 글자, 길 안내(아), 하
int LEAVE[12][8];                                                       // e 방향으로 들어와 v번 가운뎃소리를 지나면 나가는 방향
int low(u32 x) { return __builtin_ctz(x); }

struct State {                               // 배치하다 만 격자. 배열은 글자 번호로 찾는다
    int op[26]; u32 vowels[26];              // 글자의 명령, 가능한 가운뎃소리의 비트
    signed char roles[26][8];                // roles[z][e] = e 방향으로 들어왔을 때 맡은 노드
    u32 todo[26], hosts[26];                 // 나가는 길을 아직 정하지 않은 방향, 이 글자가 맡기로 한 노드들
    u32 placed; int left;                    // 자리를 얻은 노드들, 아직 비어 있는 글자 수
};

struct Layout {
    const chart::Chart& chart; vector<int> rows; long long count = 0, limit = LLONG_MAX;   // 살핀 상태 수와 그 한도
    map<int, u32> with_op;                   // 명령 -> 그 명령을 쓰는 노드들의 비트
    vector<vector<int>> into;                // 노드로 들어오는 노드들
    vector<pair<int, int>> cells;            // 글자 번호 -> 줄, 칸
    int next[26][8]; vector<int> before[26][8]; State answer;

    Layout(const chart::Chart& c, vector<int> r) : chart(c), rows(r), into(c.size()) {
        for (size_t i = 0; i < c.size(); i++) with_op[c[i].op] |= 1u << i;
        for (size_t i = 0; i < c.size(); i++) { if (c[i].yes >= 0) into[c[i].yes].push_back(i); if (c[i].no >= 0) into[c[i].no].push_back(i); }
        map<pair<int, int>, int> number;
        for (size_t y = 0; y < rows.size(); y++) for (int x = 0; x < rows[y]; x++) { number[{y, x}] = cells.size(); cells.push_back({y, x}); }
        for (size_t z = 0; z < cells.size(); z++) for (int e = 0; e < 8; e++) {
            auto to = walk(cells[z].first, cells[z].second, e);
            next[z][e] = number.count(to) ? number[to] : -1;
            if (next[z][e] >= 0) before[next[z][e]][e].push_back(z);
        }
    }
    pair<int, int> walk(int r, int c, int e) {                          // 글자가 있는 칸에 닿을 때까지 e 방향으로 간다
        int d = e >> 1, s = (e & 1) + 1, h = rows.size(), w = *max_element(rows.begin(), rows.end());
        for (int step = 0; step < 100; step++) {
            if (d == 0) { c += s; if (c > w) c = 0; }
            else if (d == 2) { c -= s; if (c < 0) c = max(0, rows[r] - 1); }
            else if (d == 1) { r += s; if (r >= h) { for (r = 0; r < h && c >= rows[r];) r++; if (r == h) r = 0; } }
            else { r -= s; if (r < 0) { for (r = h - 1; r >= 0 && c >= rows[r];) r--; if (r < 0) r = 0; } }
            if (c < rows[r]) return {r, c};
        }
        return {-1, -1};
    }
    bool same_op(const State& s, int z, int op) {                       // 글자 z가 맡은 노드들의 명령이 모두 op인가
        for (int p : s.roles[z]) if (p >= 0 && chart[p].op != op) return false;
        return true;
    }

    // ── 가지치기: 여기서 false면 이 길로는 절대 안 된다 ──
    int need(u32 placed) {                                              // 앞으로 꼭 더 있어야 하는 글자 수: 자리를 못 얻은 노드가 있는 명령의 가짓수
        int n = 0;
        for (auto& [op, nodes] : with_op) n += (nodes & ~placed) != 0;
        return n;
    }
    int need_open(const State& s) {                                     // 위와 같되, 명령만 정해지고 비어 있는 칸도 센다
        int waiting[19 * 28] = {}, total = 0;
        for (size_t z = 0; z < cells.size(); z++) if (s.op[z] == FREE && s.todo[z]) {
            int op = chart[s.roles[z][low(s.todo[z])]].op;
            if (same_op(s, z, op)) waiting[op]++; else total++;
        }
        for (auto& [op, nodes] : with_op) total += max(int((nodes & ~s.placed) != 0), waiting[op]);
        return total;
    }
    // 글자 z가 e 방향에서 노드 p로 이어질 수 있는가. spare = 길 안내용 글자를 쓸 여유가 있는가
    bool accepts(const State& s, int z, int e, int p, bool spare) {
        if (z < 0) return false;
        if (s.roles[z][e] >= 0) return s.roles[z][e] == p;
        if (s.op[z] != FREE) return s.op[z] == NOP || (s.op[z] == chart[p].op && (s.hosts[z] >> p & 1));
        return spare || same_op(s, z, chart[p].op);
    }
    // 글자 z에서 노드 p가 e 방향으로 나가도 되는가. 실패하는 갈래는 저절로 반대쪽 e ^ 4로 간다
    bool exits(const State& s, int z, int e, int p, bool spare, bool passing = false) {
        if (passing) return accepts(s, next[z][e], e, p, spare);
        return (chart[p].yes < 0 || accepts(s, next[z][e], e, chart[p].yes, spare))
            && (chart[p].no < 0 || accepts(s, next[z][e ^ 4], e ^ 4, chart[p].no, spare));
    }
    // 방향을 정하지 않는 가운뎃소리 v를 쓸 때, 노드 p가 정말 e 방향에서 들어올 수 있는가
    bool reachable(const State& s, int z, int e, int p, int v, bool spare) {
        if (z == 0 && e == 2 && p == 0) return true;
        int out = LEAVE[v][e], ahead = next[z][out], behind = next[z][out ^ 4], yes = chart[p].yes, no = chart[p].no;
        for (int y : before[z][e]) {
            if (spare || s.op[y] == NOP) return true;
            for (int q : into[p]) {
                int op = chart[q].op;
                if (s.op[y] != FREE && s.op[y] != op) continue;
                if (ahead == y && yes >= 0 && chart[yes].op != op) continue;
                if (behind == y && no >= 0 && chart[no].op != op) continue;
                return true;
            }
        }
        return false;
    }

    // ── 정해진 것에서 저절로 따라 나오는 것 채우기 ──
    bool assign(State& s, int z, int e, int p, bool from_nop) {
        if (z < 0) return false;
        if (s.roles[z][e] >= 0) {
            if (s.roles[z][e] != p) return false;
            if (from_nop && s.op[z] == NOP && !(s.todo[z] >> e & 1)) {  // 길 안내만 하며 영원히 도는지 본다
                for (int step = 0; step < 230; step++) {
                    if (s.op[z] != NOP || (s.todo[z] >> e & 1)) return true;
                    e = LEAVE[low(s.vowels[z])][e]; z = next[z][e];
                    if (z < 0 || s.roles[z][e] < 0) return true;
                }
                return false;
            }
            return true;
        }
        if (s.op[z] != FREE && s.op[z] != NOP && (s.op[z] != chart[p].op || !(s.hosts[z] >> p & 1))) return false;
        s.roles[z][e] = p; s.todo[z] |= 1u << e;
        return true;
    }
    bool spread(State& s) {
        for (bool again = true; again;) {
            again = false;
            for (size_t z = 0; z < cells.size(); z++) if (s.op[z] != FREE && s.todo[z])
                for (int e = 0; e < 8; e++) if (s.todo[z] >> e & 1) {
                    u32 outs = 0;
                    if (s.op[z] == HLT) outs = 1; else for (u32 m = s.vowels[z]; m; m &= m - 1) outs |= 1u << LEAVE[low(m)][e];
                    if (outs & (outs - 1)) continue;
                    s.todo[z] &= ~(1u << e); again = true;
                    if (s.op[z] == HLT) continue;
                    int out = low(outs), p = s.roles[z][e];
                    if (s.op[z] == NOP) { if (!assign(s, next[z][out], out, p, true)) return false; continue; }
                    if (chart[p].yes >= 0 && !assign(s, next[z][out], out, chart[p].yes, false)) return false;
                    if (chart[p].no >= 0 && !assign(s, next[z][out ^ 4], out ^ 4, chart[p].no, false)) return false;
                }
        }
        return true;
    }

    // ── 갈래 나누기 ──
    bool solve(State s) {
        if (++count > limit) return false;
        if (!spread(s) || s.left < need(s.placed) || s.left < need_open(s)) return false;
        bool spare = s.left - 1 >= need(s.placed); int best = 1000, z = -1;
        for (size_t y = 0; y < cells.size(); y++) if (s.todo[y]) {      // 고를 수 있는 길이 가장 적은 글자를 먼저 정한다
            int bonus = 0, w = ways(s, y, spare, bonus);
            if (!w) return false;                                       // 막다른 길인지는 보정하기 전의 수로 가린다
            if (w + bonus < best) { best = w + bonus; z = y; }
        }
        if (z < 0) { if (need(s.placed)) return false; answer = s; return true; }   // 할 일이 없으면 다 놓은 것이다
        return choose(s, z, spare);
    }
    int ways(const State& s, int z, bool spare, int& bonus) {
        int e0 = low(s.todo[z]), p0 = s.roles[z][e0], op = chart[p0].op, n = 0;
        if (s.op[z] != FREE) {
            u32 outs = 0; for (u32 m = s.vowels[z]; m; m &= m - 1) outs |= 1u << LEAVE[low(m)][e0];
            for (; outs; outs &= outs - 1) n += exits(s, z, low(outs), p0, spare, s.op[z] == NOP);
            return n;
        }
        if (same_op(s, z, op)) {
            if (op == HLT) n = 1; else for (int out = 0; out < 8; out++) n += exits(s, z, out, p0, spare);
            u32 nodes = with_op[op], fresh = nodes & ~s.placed;
            if (fresh & (fresh - 1)) bonus = -2; else if ((nodes & (nodes - 1)) && fresh) bonus = 2;   // 순서만 바꾼다
        }
        return n + (spare ? 8 : 0);
    }
    bool choose(const State& s, int z, bool spare) {
        int e0 = low(s.todo[z]), p0 = s.roles[z][e0], op = chart[p0].op;
        auto fixed = [&](int op, u32 hosts, u32 placed, int left, u32 vowels) {
            State t = s; t.op[z] = op; t.hosts[z] = hosts; t.placed = placed; t.left = left; t.vowels[z] = vowels; return t;
        };
        if (s.op[z] != FREE) {                                          // 명령은 정해졌고 나가는 방향만 고른다
            for (int out = 0; out < 8; out++) {
                u32 group = 0; for (u32 m = s.vowels[z]; m; m &= m - 1) if (LEAVE[low(m)][e0] == out) group |= m & -m;
                if (group && exits(s, z, out, p0, spare, s.op[z] == NOP) && solve(fixed(s.op[z], s.hosts[z], s.placed, s.left, group))) return true;
            }
            return false;
        }
        u32 mine = 0; for (int p : s.roles[z]) if (p >= 0) mine |= 1u << p;
        if (same_op(s, z, op)) {
            u32 nodes = with_op[op], placed = s.placed | mine;
            if (!(mine & (mine - 1)) && s.left - 1 >= need(placed)) {   // (가) 한 노드만 맡는다
                bool loose = spare || s.left - 2 >= need(placed);
                if (op == HLT) { if (solve(fixed(op, mine, placed, s.left - 1, 1))) return true; }
                else for (int out = 0; out < 8; out++) if (exits(s, z, out, p0, loose)) {
                    u32 vowels = 1u << out;
                    for (int v = 8; v < 12; v++) if (LEAVE[v][e0] == out && reachable(s, z, e0, p0, v, spare)) vowels |= 1u << v;
                    if (solve(fixed(op, mine, placed, s.left - 1, vowels))) return true;
                }
            }
            for (u32 sub = nodes & (nodes - 1) ? nodes : 0; sub; sub = (sub - 1) & nodes) {   // (나) 여러 노드를 겸한다
                u32 placed = s.placed | sub;
                if ((sub & mine) != mine || !(sub & (sub - 1)) || s.left - 1 < need(placed)) continue;
                bool loose = spare || s.left - 2 >= need(placed);
                for (int v = 8; v < 12; v++) {
                    bool ok = true;
                    for (int e = 0; ok && e < 8; e++) if (int p = s.roles[z][e]; p >= 0) ok = exits(s, z, LEAVE[v][e], p, loose) && reachable(s, z, e, p, v, loose);
                    if (ok && share(fixed(op, sub, placed, s.left - 1, 1u << v), z, v, sub & ~mine, loose)) return true;
                }
            }
        }
        if (spare) for (int out = 0; out < 8; out++) if (exits(s, z, out, p0, true, true)) {  // (다) 길 안내만 한다
            u32 vowels = 0; for (int v = 0; v < 12; v++) if (LEAVE[v][e0] == out) vowels |= 1u << v;
            if (solve(fixed(NOP, ~0u, s.placed, s.left - 1, vowels))) return true;
        }
        return false;
    }
    bool share(const State& s, int z, int v, u32 rest, bool spare) {    // 겸하기로 한 노드마다 들어오는 방향을 정한다
        if (!rest) return solve(s);
        int p = low(rest);
        for (int e = 0; e < 8; e++) if (s.roles[z][e] < 0 && exits(s, z, LEAVE[v][e], p, spare) && reachable(s, z, e, p, v, spare)) {
            State t = s; t.roles[z][e] = p; t.todo[z] |= 1u << e; count++;
            if (share(t, z, v, rest & (rest - 1), spare)) return true;
        }
        return false;
    }
    string find() {                                                     // 놓은 코드. 없으면 빈 문자열. 실행은 첫 글자에서 아래로 시작한다
        State s; memset(&s, 0, sizeof s); memset(s.op, -1, sizeof s.op); memset(s.roles, -1, sizeof s.roles);
        s.left = cells.size(); s.roles[0][2] = 0; s.todo[0] = 1 << 2;
        if (!solve(s)) return "";
        string text; int row = cells[0].first;
        for (size_t z = 0; z < cells.size(); z++) {
            for (; row < cells[z].first; row++) text += "\n";
            int op = answer.op[z];
            text += op == FREE ? "?" : aheui::utf8(0xAC00 + op / 28 * 588 + VOWELS[low(answer.vowels[z])] * 28 + op % 28);
        }
        return text;
    }
};

void shapes(int lines, int letters, vector<int>& rows, const function<void()>& each) {   // 글자 수의 합이 letters인 모든 모양. 빈 줄도 친다
    if (lines == 1) { rows.push_back(letters); each(); rows.pop_back(); return; }
    for (int first = 0; first <= letters; first++) { rows.push_back(first); shapes(lines - 1, letters - first, rows, each); rows.pop_back(); }
}

// 글자마다 명령이 다른 격자를 만든다. 노드가 글자보다 많아서 글자를 겸하지 않으면 놓을 수 없다
int selftest(int seed, int want) {
    const vector<string> pool = {"방", "발", "망", "맣", "빠", "파", "다", "타", "자", "차", "사", "산", "샇", "싸", "싼", "쌓"};
    mt19937 rng(seed); int done = 0, shared = 0, missed = 0, wrong = 0, over = 0;
    while (done < want) {
        vector<int> rows(1 + rng() % 3, 1); for (int extra = 4 + rng() % 5; extra--;) rows[rng() % rows.size()]++;
        auto ops = pool; shuffle(ops.begin(), ops.end(), rng); if (rng() % 3 == 0) ops[rng() % 5] = "아";
        string text; size_t k = 0, letters = 0;
        for (size_t y = 0; y < rows.size(); y++) {
            if (y) text += "\n";
            for (int x = 0; x < rows[y]; x++, letters++) text += aheui::utf8(aheui::letters(ops[k++])[0][0] + 28 * VOWELS[rng() % 2 ? rng() % 8 : 8 + rng() % 4]);
        }
        chart::Chart c;
        try { c = chart::extract(text); } catch (runtime_error&) { continue; }
        if (c.size() < 5 || c.size() > 31) continue;
        Layout layout(c, rows); layout.limit = 20000000; string code = layout.find(); done++; shared += c.size() > letters;
        if (code.empty()) { (layout.count > layout.limit ? over : missed)++; continue; }
        for (size_t at; (at = code.find('?')) != string::npos;) code.replace(at, 1, "아");
        wrong += chart::extract(code) != c;
    }
    cout << "격자 " << done << "개 (노드가 글자보다 많은 것 " << shared << "개): 놓침 " << missed << ", 다른 흐름도 " << wrong << ", 한도 초과 " << over << "\n";
    return missed || wrong;
}

int main(int argc, char** argv) {
    if (argc < 3) { cerr << "사용: ./layout 코드.aheui 8,7,8   또는   ./layout 코드.aheui all 줄수 글자수\n"; return 1; }
    for (int v = 0; v < 12; v++) for (int e = 0; e < 8; e++)
        LEAVE[v][e] = v < 8 ? v : v == 11 || (v == 9 && (e & 2)) || (v == 10 && !(e & 2)) ? e ^ 4 : e;
    if (string(argv[1]) == "selftest") return selftest(atoi(argv[2]), atoi(argv[3]));
    auto c = *chart::trim(chart::extract(aheui::slurp(string(argv[1]))), chart::cases());
    long long tried = 0, found = 0, total = 0; auto start = chrono::steady_clock::now(); vector<int> rows;
    auto each = [&] {
        Layout layout(c, rows); string code = layout.find(); tried++; total += layout.count;
        if (!code.empty()) { found++; for (int n : rows) cout << n << " "; cout << ": 있음\n" << code << "\n"; }
    };
    if (string(argv[2]) == "all") shapes(atoi(argv[3]), atoi(argv[4]), rows, each);
    else { stringstream s(argv[2]); string n; while (getline(s, n, ',')) rows.push_back(stoi(n)); each(); }
    cout << "모양 " << tried << "개, 놓을 수 있는 모양 " << found << "개, 살핀 상태 " << total << "개\n";
    cerr << fixed << setprecision(1) << chrono::duration<double>(chrono::steady_clock::now() - start).count() << "초\n";
}
