// 검사기: 아희 코드와 옮긴 코드가 같은 비교를 같은 차례로 하고 같은 답을 내는지 본다
// 빌드: g++ -O2 -std=c++20 -o check check.cpp      사용: ./check [시험 횟수]
#include "aheui.hpp"
#define NO_MAIN
#define GE
static std::vector<std::pair<long long, long long>> mine;
static bool ge(long long b, long long a) { mine.push_back({b, a}); return b >= a; }
namespace s1 {
#include "sort1.cpp"
}
namespace s2 {
#include "sort2.cpp"
}
namespace s3 {
#include "sort3.cpp"
}
int main(int argc, char** argv) {
    using namespace std;
    int count = argc > 1 ? atoi(argv[1]) : 300;
    struct Pair { string name; string (*solve)(istream&); bool both; };
    for (auto& [name, solve, both] : {Pair{"sort23.aheui", s1::solve, false}, Pair{"sort23_boj.aheui", s2::solve, true}, Pair{"sort24_boj.aheui", s3::solve, true}, Pair{"sort22.aheui", s3::solve, true}, Pair{"sort21.aheui", s3::solve, false}, Pair{"sort21_boj.aheui", s2::solve, false}}) {
        string code = aheui::slurp(name); mt19937 rng(2750); long long compared = 0;
        vector<vector<int>> tests = {{5}, {0}, {-1000, 1000}, {0, 1}, {1, 0}, {3, 0, -3}};
        for (int t = 0; t < count; t++) {
            int big = array{3, 10, 1000}[rng() % 3]; vector<int> all(2 * big + 1);
            iota(all.begin(), all.end(), -big); shuffle(all.begin(), all.end(), rng);
            all.resize(1 + rng() % min<int>(30, all.size())); tests.push_back(all);
        }
        for (auto& nums : tests) {
            string data = to_string(nums.size()) + "\n", answer; vector<pair<long long, long long>> seen;
            for (int v : nums) data += to_string(v) + "\n";
            auto sorted = nums; sort(sorted.begin(), sorted.end());
            for (int v : sorted) answer += to_string(v) + "\n";
            auto res = aheui::run(code, data, false, 1e9, [&](aheui::Machine& m, int op) {
                auto& q = m.store[m.sel];
                if (op == aheui::J && q.size() > 1) seen.push_back({q.end()[-2], q.end()[-1]});
            });
            mine.clear(); istringstream in(data); string text = solve(in);
            bool ok = res.out == answer && text == answer && res.code == 0 && seen == mine;
            if (both) { auto o = aheui::run(code, data, true); ok = ok && o.out == answer && o.code == 0; }
            if (!ok) { cout << name << ": 다르다\n" << data; return 1; }
            compared += seen.size();
        }
        cout << name << ": 입력 " << tests.size() << "개에서 답과 비교 순서가 모두 같다 (비교 " << compared << "번)"
             << (both ? ", 옛 판의 크기 세기로도 옳다" : "") << "\n";
    }
}
