// 코드 2 (sort23_boj.aheui)을 그대로 옮긴 것.  A = 기본 스택, P = 통로.  ㄴ 스택은 비교할 때만 쓴다
#include <bits/stdc++.h>
using namespace std;

#ifndef GE
bool ge(long long b, long long a) { return b >= a; }   // 자 : 먼저 넣은 b가 나중에 넣은 a 이상인가
#endif

string solve(istream& in) {
    vector<long long> A, P; string out; long long c, x;
    auto swap2 = [&] { swap(A.end()[-1], A.end()[-2]); };                    // 파
    auto move = [](auto& from, auto& to) { to.push_back(from.back()); from.pop_back(); };   // ㅆ
    in >> c;
    while (c) { c -= ge(c, c); in >> x; A.push_back(x); }   // 읽기 : c - (c >= c) = c - 1
    A.push_back(c);                                         // 다 쓴 카운터 0이 더미가 된다
    for (;;) {
        move(A, P);                                         // 더미를 치운다
        if (A.empty()) return out;                          // 망이 실패하고 하로 끝난다
        while (A.size() > 1) {                              // 고르기 : 파가 실패할 때까지
            swap2();
            if (A.back() == 0) {                            // 카운터 검사 칸을 지나다가 0에 걸리면
                while (!P.empty()) move(P, A);              // 모두 되돌리고
                move(A, P);                                 // 처음부터 다시 고른다
                continue;
            }
            do { x = A.back(); swap2(); } while (ge(x, A.back()));
            move(A, P);                                     // 큰 쪽을 통로로 보낸다
        }
        out += to_string(A.back()) + "\n"; A.pop_back();
        while (!P.empty()) move(P, A);                      // 되돌리면 더미가 다시 맨 위로 온다
    }
}

#ifndef NO_MAIN
int main() { cout << solve(cin); }
#endif
