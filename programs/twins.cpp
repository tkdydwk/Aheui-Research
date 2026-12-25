// 쌍둥이 실행 실험: 명령 하나를 빼면 서로 다른 입력을 구별하지 못한다는 것을 무작위 흐름도에서 본다 (본문 2.2)
//   이 실험은 증명이 아니다. 증명은 AheuiSort.lean의 need_br, need_dup에 있다
// 빌드: g++ -O2 -std=c++20 -o twins twins.cpp      사용: ./twins [흐름도 수] [씨앗]
#include "flowchart.hpp"
using namespace std;
const vector<string> OPS = {"방","방","발","망","망","맣","빠","파","다","타","자","차","사","산","싸","싼"};   // 읽기와 쓰기를 더 자주 뽑는다
struct Run { vector<int> path; vector<string> out; bool done = false; };          // 지나간 노드들, 출력 조각들, 끝났는가

Run run(const chart::Chart& c, const string& data) {
    aheui::Machine m(data); Run r; int i = 0;
    for (int limit = 300; limit--;) {
        r.path.push_back(i);
        if (c[i].op == chart::HALT) { r.done = true; return r; }
        auto& q = m.store[m.sel]; size_t before = m.out.size(); bool ok;
        if (chart::name(c[i].op) == "맣" && !q.empty()) { auto v = m.sel == aheui::QUEUE ? q.front() : q.back(); if (v < 0 || v > 127) return r; }
        try { ok = m.exec(c[i].op / 28, c[i].op % 28); } catch (runtime_error&) { return r; }   // 수가 없는 곳에서 방을 했다
        if (m.out.size() > before) r.out.push_back(m.out.substr(before));
        i = ok ? c[i].yes : c[i].no;
    }
    return r;
}
// 세 출력이 조각 하나만 다르거나, 둘이 같은가. 다른 조각은 모두 줄바꿈이 없거나 모두 한 글자다
bool one_piece(const vector<Run>& r) {
    set<string> texts; set<size_t> sizes;
    for (auto& x : r) { string t; for (auto& p : x.out) t += p; texts.insert(t); sizes.insert(x.out.size()); }
    if (texts.size() < 3) return true;
    if (sizes.size() > 1) return false;
    int odd = 0; bool plain = true, single = true;
    for (size_t k = 0; k < r[0].out.size(); k++) if (r[0].out[k] != r[1].out[k] || r[0].out[k] != r[2].out[k]) {
        odd++;
        for (auto& x : r) { plain &= x.out[k].find('\n') == string::npos; single &= x.out[k].size() == 1; }
    }
    return odd == 1 && (plain || single);
}
int main(int argc, char** argv) {
    int count = argc > 1 ? atoi(argv[1]) : 20000, seed = argc > 2 ? atoi(argv[2]) : 1;
    for (string ban : {"없음", "차", "빠"}) {
        mt19937 rng(seed); int split = 0, checked = 0, broken = 0; vector<int> ops;
        for (auto& s : OPS) if (s != ban) { int k = aheui::letters(s)[0][0] - 0xAC00; ops.push_back(k / 588 * 28 + k % 28); }
        for (int t = 0; t < count; t++) {
            int n = 6 + rng() % 11; chart::Chart c;                    // 앞으로 가는 갈래를 많이 두어야 잘 끝난다
            for (int i = 0; i < n - 1; i++) c.push_back({ops[rng() % ops.size()], rng() % 9 ? i + 1 : int(rng() % n), int(rng() % n)});
            c.push_back({chart::HALT, -1, -1});
            auto a = run(c, "1\n5\n").path, b = run(c, "4\n1\n2\n3\n4\n").path;
            split += !equal(a.begin(), a.begin() + min(a.size(), b.size()), b.begin());   // 두 입력이 다른 길로 갈라졌는가
            vector<Run> three; for (string y : {"1", "3", "4"}) three.push_back(run(c, "2\n2\n" + y + "\n"));
            if (three[0].done && three[1].done && three[2].done) { checked++; broken += !one_piece(three); }
        }
        cout << "뺀 명령 " << ban << ": [5]와 [1,2,3,4]가 갈라진 흐름도 " << split << "개, [2,1] [2,3] [2,4]에서 모두 끝난 "
             << checked << "개 가운데 세 출력이 두 곳 이상 다른 것 " << broken << "개\n";
    }
}
