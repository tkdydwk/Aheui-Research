// 흐름도 줄이기: 답이 맞는 흐름도를 조금씩 바꾸면서 노드가 적은 쪽으로 떠돈다 (본문 6.1)
// 빌드: g++ -O3 -march=native -std=c++20 -o shrink shrink.cpp
// 사용: ./shrink naive.chart 초 [씨앗]        코드.aheui도 넣을 수 있다
#include "flowchart.hpp"
using namespace std; using chart::Chart;

static const vector<string> OPS = {"방","발","망","맣","빠","파","다","타","자","차","사","산","샇","싸","싼","쌓","하"};
enum { RD, FIVE, NUM, CHR, DUP, SWP, ADD, SUB, CMP, BR, SA, SN, SH, MA, MN, MH, HLT };
static const int NEED[] = {0, 0, 1, 1, 1, 2, 2, 2, 2, 1, 0, 0, 0, 1, 1, 1, 0};
static mt19937_64 rng;
static int pick(int n) { return rng() % n; }

struct Fast { int n; array<signed char, 64> op, yes, no; };        // 빨리 돌리려고 배열로 적은 흐름도
struct Case { vector<int> in, out; };
static vector<Case> tests;

// 스택 세 개짜리 기계. 비어 있는 갈래(-1)를 만나면 갈 곳을 그 자리에서 아무렇게나 정한다
static bool passes(Fast& f, const Case& t, array<unsigned char, 64>& used) {
    int stack[3][80], size[3] = {0, 0, 0}, last = 0, sel = 0, at = 0; size_t in = 0, out = 0;
    auto push = [&](int s, int v) { stack[s][size[s]++] = v; if (s == 2) last = v; };
    int n = t.in.size(), limit = 24 * n * n + 60 * n + 60;
    for (int i = 0; limit--; ) {
        int op = f.op[i]; int *s = stack[sel], &k = size[sel]; bool ok = k >= NEED[op];
        if (max({size[0], size[1], size[2]}) > 70) return false;
        if (ok) switch (op) {
            case RD: if (in == t.in.size()) return false; push(sel, t.in[in++]); break;
            case FIVE: push(sel, 5); break;
            case NUM: if (at || out == t.out.size() || s[--k] != t.out[out]) return false; at = 1; break;     // 수 다음은 줄바꿈
            case CHR: if (!at || s[--k] != 10) return false; at = 0; out++; break;
            case DUP: push(sel, sel == 2 ? last : s[k - 1]); break;
            case SWP: swap(s[k - 1], s[k - 2]); break;
            case ADD: k--; s[k - 1] += s[k]; if (sel == 2) last = s[k - 1]; break;
            case SUB: k--; s[k - 1] -= s[k]; if (sel == 2) last = s[k - 1]; break;
            case CMP: k--; s[k - 1] = s[k - 1] >= s[k]; if (sel == 2) last = s[k - 1]; break;
            case BR: ok = s[--k] != 0; break;
            case SA: case SN: case SH: sel = op - SA; break;
            case MA: case MN: case MH: { int v = s[--k]; push(op - MA, v); break; }
            case HLT: return out == t.out.size() && !at && (!k || !(s[k - 1] & 255));
        }
        used[i] |= ok ? 1 : 2;
        auto& to = ok ? f.yes[i] : f.no[i];
        if (to < 0) to = pick(f.n);
        i = to;
    }
    return false;
}
static Fast pack(const Chart& c) {
    Fast f; f.n = c.size();
    for (int i = 0; i < f.n; i++) { f.op[i] = find(OPS.begin(), OPS.end(), chart::name(c[i].op)) - OPS.begin(); f.yes[i] = c[i].yes; f.no[i] = c[i].no; }
    return f;
}
static Chart unpack(const Fast& f, const array<unsigned char, 64>& used) {            // 쓰지 않은 갈래를 버리고 같은 노드를 합친다
    static const vector<int> code = [] { vector<int> v; for (auto& s : OPS) { int k = aheui::letters(s)[0][0] - 0xAC00; v.push_back(k / 588 * 28 + k % 28); } return v; }();
    Chart c;
    for (int i = 0; i < f.n; i++) c.push_back({code[f.op[i]], used[i] & 1 ? f.yes[i] : -1, used[i] & 2 ? f.no[i] : -1});
    return chart::merge(chart::renumber(c));
}
// 바꾸기: 갈래 돌리기, 명령 바꾸기, 노드 끼워 넣기, 노드 건너뛰기, 노드 복제하기 가운데 1~4번
static void mutate(Fast& f) {
    for (int times = 1 + pick(4); times--;) {
        int i = pick(f.n), j = pick(f.n); auto& arrow = pick(3) ? f.yes[i] : f.no[i];
        switch (pick(6)) {
            case 0: case 1: arrow = j; break;
            case 2: f.op[i] = pick(HLT); break;
            case 3: if (f.n < 60) { f.op[f.n] = pick(HLT); f.yes[f.n] = arrow; f.no[f.n] = pick(2) ? int(arrow) : -1; arrow = f.n++; } break;
            case 4: arrow = pick(3) ? f.yes[j] : f.no[j]; break;
            case 5: if (f.n < 60) { f.op[f.n] = f.op[j]; f.yes[f.n] = f.yes[j]; f.no[f.n] = f.no[j]; arrow = f.n++; } break;
        }
    }
}
int main(int argc, char** argv) {
    if (argc < 3) { cerr << "사용: ./shrink 흐름도 초 [씨앗]\n"; return 1; }
    string file = argv[1]; double seconds = atof(argv[2]); rng.seed(argc > 3 ? atoi(argv[3]) : 1);
    for (auto& [in, out] : chart::cases(80)) {
        Case t; istringstream a(in), b(out); int v;
        while (a >> v) t.in.push_back(v);
        while (b >> v) t.out.push_back(v);
        tests.push_back(t);
    }
    Chart now;
    if (file.ends_with(".aheui")) now = *chart::trim(chart::extract(aheui::slurp(file)), chart::cases());
    else {
        ifstream f(file); string op, yes, no; auto num = [](const string& s) { return s == "-" ? -1 : stoi(s); };
        while (f >> op >> yes >> no) { int k = aheui::letters(op)[0][0] - 0xAC00; now.push_back({k / 588 * 28 + k % 28, num(yes), num(no)}); }
        now = *chart::trim(now, chart::cases());
    }
    size_t best = now.size(); Chart champion = now; long long tried = 0, moved = 0; set<Chart> smallest;
    auto start = chrono::steady_clock::now(); auto clock = [&] { return chrono::duration<double>(chrono::steady_clock::now() - start).count(); };
    cout << "시작 " << best << "노드\n";
    Fast base = pack(now);
    while (tried % 1024 || clock() < seconds) {
        tried++;
        Fast f = base; mutate(f);
        array<unsigned char, 64> used{}; bool ok = true;
        for (size_t k = 0; ok && k < tests.size(); k++)
            if (!(ok = passes(f, tests[k], used)) && k && !pick(8)) swap(tests[k], tests[k - 1]);   // 잘 걸러 내는 시험을 앞으로
        if (!ok) continue;
        Chart next = unpack(f, used);
        if (next.size() > now.size() && (next.size() > best + 2 || pick(20))) continue;   // 늘어나는 쪽은 가끔만
        now = next; base = pack(now); moved++;
        if (now.size() < best) { best = now.size(); champion = now; smallest.clear(); printf("%6.1f초  %zu노드  (시도 %lld번)\n", clock(), best, tried); fflush(stdout); }
        if (now.size() == best) smallest.insert(now);
    }
    cout << "시도 " << tried << "번, 옮겨 간 횟수 " << moved << "번, 가장 작은 " << best << "노드 흐름도 " << smallest.size() << "가지\n";
    chart::print(champion);
}
