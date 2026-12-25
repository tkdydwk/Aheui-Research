// 흐름도 도구: 아희 코드에서 흐름도를 뽑고, 흐름도를 격자 없이 바로 실행한다
//   노드 = {명령, 성공하면 갈 노드, 실패하면 갈 노드}. 0번이 시작이고 -1은 쓰지 않는 갈래다
//   명령은 가운뎃소리를 ㅏ로 바꾼 글자로 적는다: 뱅 -> 방, 쑨 -> 싼
#pragma once
#include "aheui.hpp"
#include <optional>
namespace chart {
using namespace std; using aheui::ll;
struct Node { int op, yes, no; auto operator<=>(const Node&) const = default; };   // op = 첫소리 * 28 + 받침
using Chart = vector<Node>;
using Test = pair<string, string>;                                                 // 입력, 정답
const int HALT = aheui::H * 28, READ = aheui::B * 28 + 21;

inline int op_of(int cho, int tail) { return cho * 28 + (cho == aheui::M || cho == aheui::B || cho == aheui::S || cho == aheui::SS ? tail : 0); }
inline string name(int op) { return aheui::utf8(0xAC00 + op / 28 * 588 + op % 28); }
inline bool can_fail(int op) { return aheui::NEED[op / 28] > 0; }

// 0번에서 닿는 노드만 남기고, 닿는 차례로 번호를 다시 붙인다
inline Chart renumber(const Chart& c) {
    vector<int> order = {0}, id(c.size(), -1); id[0] = 0; Chart out;
    for (size_t k = 0; k < order.size(); k++)
        for (int j : {c[order[k]].yes, c[order[k]].no}) if (j >= 0 && id[j] < 0) { id[j] = order.size(); order.push_back(j); }
    for (int i : order) out.push_back({c[i].op, c[i].yes < 0 ? -1 : id[c[i].yes], c[i].no < 0 ? -1 : id[c[i].no]});
    return out;
}
// 하는 일이 똑같은 노드를 합친다: 명령이 같고 두 갈래도 같은 무리로 가면 한 무리다
inline Chart merge(const Chart& c) {
    int n = c.size(); vector<int> group(n); size_t groups = 0;
    for (int i = 0; i < n; i++) group[i] = c[i].op;
    for (;;) {
        map<array<int, 3>, int> first; vector<int> next(n);
        for (int i = 0; i < n; i++)
            next[i] = first.emplace(array{group[i], c[i].yes < 0 ? -1 : group[c[i].yes], c[i].no < 0 ? -1 : group[c[i].no]}, i).first->second;
        bool done = first.size() == groups; groups = first.size(); group = next;
        if (done) break;
    }
    Chart out = c;
    for (auto& [op, yes, no] : out) { if (yes >= 0) yes = group[yes]; if (no >= 0) no = group[no]; }
    return renumber(out);
}
// 아희 코드 -> 흐름도. 명령이 있는 칸에 어느 방향으로 들어왔는지가 한 상태다
inline Chart extract(const string& source) {
    auto grid = aheui::parse(source); using State = array<int, 4>;
    auto cell = [&](const State& s) { return s[1] < (int)grid[s[0]].size() ? grid[s[0]][s[1]] : aheui::Cell{}; };
    auto leave = [&](State s, bool ok) {
        auto here = cell(s); if (here.op >= 0) aheui::turn(here.vowel, s[2], s[3]);
        if (!ok) s[2] ^= 2;
        aheui::advance(grid, s[0], s[1], s[2], s[3]); return s;
    };
    auto land = [&](State s) {                                                     // 명령이 있는 칸이 나올 때까지 지나간다
        for (int steps = 0; cell(s).op < 0 || aheui::nothing(cell(s).op); s = leave(s, true))
            if (++steps > 100000) throw runtime_error("명령이 없는 칸만 영원히 돈다");
        return s;
    };
    vector<State> states = {land({0, 0, 1, 1})}; Chart c;
    auto id = [&](const State& s) {
        auto it = find(states.begin(), states.end(), s);
        if (it != states.end()) return int(it - states.begin());
        states.push_back(s); return int(states.size()) - 1;
    };
    for (size_t k = 0; k < states.size(); k++) {
        State s = states[k]; int op = op_of(cell(s).op, cell(s).tail);
        c.push_back({op, op == HALT ? -1 : id(land(leave(s, true))), can_fail(op) ? id(land(leave(s, false))) : -1});
    }
    return merge(c);
}
// 흐름도를 바로 실행한다. 정답이면 true. 쓴 갈래를 used에 표시한다
inline bool solves(const Chart& c, const Test& t, vector<array<bool, 2>>* used = nullptr) {
    aheui::Machine m(t.first); int i = 0;
    for (ll limit = 40 * t.first.size() * t.first.size() + 400; limit-- && i >= 0;) {
        if (c[i].op == HALT) { auto& q = m.store[m.sel]; return m.out == t.second && (q.empty() || !(q.back() & 255)); }
        if (c[i].op == READ && m.pos >= t.first.size()) return false;               // 읽을 수가 없으면 틀린 것으로 본다
        bool ok = m.exec(c[i].op / 28, c[i].op % 28);
        if (used) (*used)[i][ok] = true;
        i = ok ? c[i].yes : c[i].no;
    }
    return false;
}
inline vector<Test> cases(int count = 60, unsigned seed = 1) {
    mt19937 rng(seed);
    vector<vector<int>> lists = {{5}, {0}, {2, 1}, {1, 2}, {0, 1}, {1, 0}, {-1, 0, 1}, {3, 1, 2}, {2, 3, 1}};
    for (int k = 0; k < count; k++) {
        vector<int> all(19); iota(all.begin(), all.end(), -9); shuffle(all.begin(), all.end(), rng);
        all.resize(1 + rng() % 9); lists.push_back(all);
    }
    vector<Test> out;
    for (auto x : lists) {
        string in = to_string(x.size()) + "\n", answer;
        for (int v : x) in += to_string(v) + "\n";
        sort(x.begin(), x.end());
        for (int v : x) answer += to_string(v) + "\n";
        out.push_back({in, answer});
    }
    return out;
}
// 시험에서 한 번도 쓰이지 않은 갈래를 -1로 바꾼다. 답이 틀리면 nullopt
inline optional<Chart> trim(Chart c, const vector<Test>& tests) {
    vector<array<bool, 2>> used(c.size(), {false, false});
    for (auto& t : tests) if (!solves(c, t, &used)) return nullopt;
    for (size_t i = 0; i < c.size(); i++) { if (!used[i][1]) c[i].yes = -1; if (!used[i][0]) c[i].no = -1; }
    return merge(renumber(c));
}
inline void print(const Chart& c) {
    auto to = [](int j) { return j < 0 ? string(" ·") : (j < 10 ? " " : "") + to_string(j); };
    for (size_t i = 0; i < c.size(); i++) cout << to(i) << " " << name(c[i].op) << "  성공 " << to(c[i].yes) << "  실패 " << to(c[i].no) << "\n";
}
}  // namespace chart
