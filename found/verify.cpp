// 찾은 25자 코드들을 다시 시험한다: 빈 줄로 나눈 코드 목록을 읽어 저마다 무작위 입력을 정렬하게 한다
// 빌드: g++ -O2 -std=c++20 -I../programs -o verify verify.cpp      사용: ./verify programs_25.txt [시험 횟수]
#include "aheui.hpp"
using namespace std;
int main(int argc, char** argv) {
    string all = aheui::slurp(string(argv[1])), code; vector<string> codes; int count = argc > 2 ? atoi(argv[2]) : 200;
    for (size_t at = 0, end; at < all.size(); at = end + 2) { end = min(all.find("\n\n", at), all.size()); codes.push_back(all.substr(at, end - at)); }
    int good = 0, both = 0;
    for (auto& code : codes) {
        mt19937 rng(1); bool ok = true, old = true;
        for (int t = 0; t < count && ok; t++) {
            int big = array{3, 10, 1000}[rng() % 3]; vector<int> x(2 * big + 1); iota(x.begin(), x.end(), -big);
            shuffle(x.begin(), x.end(), rng); x.resize(1 + rng() % min<int>(25, x.size()));
            string in = to_string(x.size()) + "\n", want; for (int v : x) in += to_string(v) + "\n";
            sort(x.begin(), x.end()); for (int v : x) want += to_string(v) + "\n";
            auto passes = [&](bool older) { try { auto r = aheui::run(code, in, older, 2000000); return r.out == want && !r.code; } catch (aheui::Timeout&) { return false; } catch (exception&) { return false; } };
            ok = passes(false); old = old && passes(true);
        }
        good += ok; both += ok && old;
        if (!ok) cout << "틀림:\n" << code << "\n\n";
    }
    cout << "코드 " << codes.size() << "개 가운데 " << good << "개가 시험을 모두 통과했다. 그 가운데 " << both << "개는 옛 판의 크기 세기로도 통과했다\n";
}
