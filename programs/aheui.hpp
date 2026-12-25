// 아희 실행기 (정렬 코드에 필요한 명령 전부)
#pragma once
#include <bits/stdc++.h>
namespace aheui {
using ll = long long;
enum Cho { G, GG, N, D, DD, R, M, B, BB, S, SS, NG, J, JJ, CH, K, T, P, H };   // 첫소리 번호 = 명령
inline const int STROKES[28] = {0,2,4,4,2,5,5,3,5,7,9,9,7,9,9,8,4,4,6,2,4,1,3,4,3,4,4,3};
inline const int NEED[19]    = {0,0,2,2,2,2,1,0,1,0,1,0,2,0,1,0,2,2,0};
inline const int QUEUE = 21, PIPE = 27;                       // 받침 ㅇ = 큐, ㅎ = 통로. 나머지는 스택
inline bool nothing(int op) { return op == G || op == GG || op == NG || op == JJ || op == K; }
struct Timeout {};

// 저장 공간과 입출력. exec(명령, 받침)은 명령 하나를 실행하고 성공했는지 돌려준다
struct Machine {
    const std::string& in; bool old; size_t pos = 0; std::string out;
    std::vector<std::deque<ll>> store = std::vector<std::deque<ll>>(28);
    int sel = 0; ll size = 0, last = 0;                       // 고른 저장 공간, 세어 둔 크기, 통로에 마지막으로 넣은 값
    Machine(const std::string& data, bool old = false) : in(data), old(old) {}

    void push(int i, ll v) { store[i].push_back(v); if (i == PIPE) last = v; }
    ll pop() {
        auto& q = store[sel]; ll v;
        if (sel == QUEUE) { v = q.front(); q.pop_front(); } else { v = q.back(); q.pop_back(); }
        return v;
    }
    bool exec(int op, int tail) {
        auto& q = store[sel];
        if ((old ? size : (ll)q.size()) < NEED[op]) return false;              // 원소가 모자라면 실패
        switch (op) {
            case N: case D: case DD: case R: case T: case J: {
                ll a = pop(), b = pop(), v;
                if (op == D) v = b + a; else if (op == DD) v = b * a; else if (op == T) v = b - a; else if (op == J) v = b >= a;
                else { ll m = ((b % a) + a) % a; v = op == R ? m : (b - m) / a; }
                push(sel, v); size--; break; }
            case M: {
                ll v = pop(); size--;
                if (tail == 21) out += std::to_string(v); else if (tail == 27) out += char(v);   // 망, 맣
                break; }
            case B: push(sel, tail == 21 ? number() : tail == 27 ? chr() : STROKES[tail]); size++; break;
            case BB: if (sel == QUEUE) q.push_front(q.front()); else push(sel, sel == PIPE ? last : q.back()); size++; break;
            case P: { size_t n = q.size(); if (sel == QUEUE) std::swap(q[0], q[1]); else std::swap(q[n - 1], q[n - 2]); break; }
            case S: sel = tail; size = store[sel].size(); break;               // 옛 판은 여기서만 크기를 다시 맞춘다
            case SS: { ll v = pop(); push(tail, v); size--; break; }           // 제자리로 옮겨도 1을 뺀다: 옛 판의 버그
            case CH: size--; return pop() != 0;                                // 0이면 실패
        }
        return true;
    }
    ll number() {                                                              // 방 : 수와 그 뒤의 공백 하나를 읽는다
        bool neg = pos < in.size() && in[pos] == '-'; pos += neg; ll v = 0;
        if (pos >= in.size() || !isdigit((unsigned char)in[pos])) throw std::runtime_error("방: 읽을 수가 없다");
        while (pos < in.size() && isdigit((unsigned char)in[pos])) v = v * 10 + in[pos++] - '0';
        if (pos < in.size() && isspace((unsigned char)in[pos])) pos++;
        return neg ? -v : v;
    }
    ll chr() { return pos < in.size() ? (unsigned char)in[pos++] : (pos++, -1); }   // 밯 : 입력이 끝났으면 -1
};

struct Cell { int op = -1, vowel = 0, tail = 0; };                             // op = -1 : 한글이 아닌 글자
using Grid = std::vector<std::vector<Cell>>;

inline std::vector<std::vector<int>> letters(const std::string& src) {         // UTF-8 -> 줄마다 글자 번호
    std::vector<std::vector<int>> rows(1);
    for (size_t i = 0; i < src.size();) {
        unsigned char c = src[i];
        int len = c < 0x80 ? 1 : c < 0xE0 ? 2 : c < 0xF0 ? 3 : 4, cp = len == 1 ? c : c & (0xFF >> (len + 1));
        for (int k = 1; k < len; k++) cp = cp << 6 | (src[i + k] & 63);
        i += len;
        if (cp != '\n') rows.back().push_back(cp); else if (i < src.size()) rows.emplace_back();
    }
    return rows;
}
inline std::string utf8(int cp) {
    if (cp < 0x80) return std::string(1, char(cp));
    return {char(0xE0 | cp >> 12), char(0x80 | (cp >> 6 & 63)), char(0x80 | (cp & 63))};
}
inline Grid parse(const std::string& src) {
    Grid g;
    for (auto& row : letters(src)) {
        g.emplace_back();
        for (int cp : row) { int k = cp - 0xAC00; g.back().push_back(0 <= k && k < 11172 ? Cell{k / 588, k / 28 % 21, k % 28} : Cell{}); }
    }
    return g;
}
// 방향 d : 0 오른쪽, 1 아래, 2 왼쪽, 3 위. 반대 방향은 d ^ 2
inline void turn(int vowel, int& d, int& s) {
    switch (vowel) {
        case 0: d = 0; s = 1; return;   case 2: d = 0; s = 2; return;          // ㅏ ㅑ
        case 4: d = 2; s = 1; return;   case 6: d = 2; s = 2; return;          // ㅓ ㅕ
        case 8: d = 3; s = 1; return;   case 12: d = 3; s = 2; return;         // ㅗ ㅛ
        case 13: d = 1; s = 1; return;  case 17: d = 1; s = 2; return;         // ㅜ ㅠ
    }
    bool vertical = d & 1;
    if ((vowel == 18 && vertical) || (vowel == 20 && !vertical) || vowel == 19) d ^= 2;   // ㅡ ㅣ ㅢ
}
inline void advance(const Grid& g, int& r, int& c, int d, int s) {             // 격자 끝을 넘으면 반대편에서 이어진다
    int h = g.size(), w = 0;
    for (auto& row : g) w = std::max<int>(w, row.size());
    if (d == 0) { c += s; if (c > w) c = 0; }
    else if (d == 2) { c -= s; if (c < 0) c = std::max<int>(0, (int)g[r].size() - 1); }
    else if (d == 1) { r += s; if (r >= h) for (r = 0; c >= (int)g[r].size();) r++; }
    else { r -= s; if (r < 0) for (r = h - 1; c >= (int)g[r].size();) r--; }
}
struct Result { std::string out; int code; ll steps; };

template <class Watch>
Result run(const std::string& src, const std::string& in, bool old, ll limit, Watch watch) {
    Grid g = parse(src); Machine m(in, old);
    int r = 0, c = 0, d = 1, s = 1; ll steps = 0;
    for (;;) {
        if (c < (int)g[r].size() && g[r][c].op >= 0) {
            auto [op, vowel, tail] = g[r][c];
            turn(vowel, d, s);
            if (!nothing(op)) {
                if (++steps > limit) throw Timeout{};
                if (op == H) { auto& q = m.store[m.sel]; return {m.out, q.empty() ? 0 : int((m.sel == QUEUE ? q.front() : q.back()) & 255), steps}; }
                watch(m, op);
                if (!m.exec(op, tail)) d ^= 2;                                 // 실패하면 반대로 간다
            }
        }
        advance(g, r, c, d, s);
    }
}
inline Result run(const std::string& src, const std::string& in, bool old = false, ll limit = 4000000000LL) {
    return run(src, in, old, limit, [](Machine&, int) {});
}
inline std::string slurp(std::istream& f) { return {std::istreambuf_iterator<char>(f), {}}; }
inline std::string slurp(const std::string& name) { std::ifstream f(name); return slurp(f); }
}  // namespace aheui
