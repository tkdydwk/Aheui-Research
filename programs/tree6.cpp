// 여섯 가지 명령으로 충분하다: 유한한 표 {입력: 출력}을 그대로 계산하는 아희 코드를 만든다 (본문 2.3)
//   쓰는 명령은 밯 빠 타 차 맣 하 여섯 가지이고, 아와 우는 길 안내만 한다
// 빌드: g++ -O2 -std=c++20 -o tree6 tree6.cpp
// 사용: ./tree6 [수의 개수 한도] [절댓값 한도]     작은 정렬 문제의 코드를 tree6.aheui에 쓰고 모든 입력에서 확인한다
#include "aheui.hpp"
using namespace std;
using Ops = vector<string>;
struct Tree { Ops ops; shared_ptr<Tree> yes, no; };               // 차례로 할 명령, 차가 0이 아니면 yes, 0이면 no
struct Row { vector<int> text; string out; };
using Cells = map<pair<int, int>, string>;                        // (줄, 칸) -> 글자

// v를 넣는다. 입력이 끝나면 밯은 -1을 넣으므로 -1 - (-1) = 0, n - (-1) = n + 1이다
Ops constant(int v) {
    if (v == -1) return {"밯"};
    Ops ops = {"밯", "밯", "타"};
    while (v--) { ops.push_back("밯"); ops.push_back("타"); }
    return ops;
}
void append(Ops& a, const Ops& b) { a.insert(a.end(), b.begin(), b.end()); }

// 스택 맨 위가 k번째 글자일 때 남은 후보 rows를 가려내는 나무
shared_ptr<Tree> ask(const vector<Row>& rows, int k) {
    auto t = make_shared<Tree>();
    if (rows.size() == 1) {                                       // 입력을 알아냈다: 정답을 출력하고 끝낸다
        for (char ch : rows[0].out) { append(t->ops, constant(ch)); t->ops.push_back("맣"); }
        t->ops.push_back("하"); return t;
    }
    int v = INT_MAX; for (auto& row : rows) v = min(v, row.text[k]);
    vector<Row> same, other; for (auto& row : rows) (row.text[k] == v ? same : other).push_back(row);
    auto down = make_shared<Tree>(); down->ops = {"차"}; (v ? down->yes : down->no) = ask(same, k - 1);   // v를 버리고 다음 글자로
    if (other.empty()) return down;
    t->ops = {"빠"}; append(t->ops, constant(v)); append(t->ops, {"타", "차"});      // 복제해서 v를 빼고 0인지 본다
    t->yes = ask(other, k); t->no = down;
    return t;
}
string down_vowel(const string& op) { return aheui::utf8(aheui::letters(op)[0][0] + 13 * 28); }   // ㅏ -> ㅜ

// 나무를 격자에 놓는다. 명령은 아래로 잇고, 차에서 0이 아니면 오른쪽, 0이면 왼쪽으로 간다. 뿌리는 (0, 0)이고 위에서 들어온다
tuple<Cells, int, int> place(const Tree& t) {                     // 글자들, 왼쪽 너비, 오른쪽 너비
    Cells cells; int row = t.ops.size() - 1, left = 0, right = 0;
    for (int r = 0; r <= row; r++) cells[{r, 0}] = down_vowel(t.ops[r]);
    if (t.ops.back() == "하") return {cells, 0, 0};
    cells[{row, 0}] = "차";
    for (int side : {1, -1}) {
        auto& child = side > 0 ? t.yes : t.no; if (!child) continue;
        auto [sub, l, r] = place(*child);
        int shift = side > 0 ? l + 1 : -(r + 1);
        cells[{row, shift}] = "우";
        for (auto& [at, ch] : sub) cells[{row + 1 + at.first, shift + at.second}] = ch;
        if (side > 0) right = shift + r; else left = l - shift;
    }
    return {cells, left, right};
}
string build(const vector<pair<string, string>>& table) {
    size_t n = 0; for (auto& [text, out] : table) n = max(n, text.size());           // 밯을 n번 하면 입력을 다 읽고 뒤는 -1로 찬다
    vector<Row> rows;
    for (auto& [text, out] : table) { Row row{{text.begin(), text.end()}, out}; row.text.resize(n, -1); rows.push_back(row); }
    auto t = ask(rows, n - 1); t->ops.insert(t->ops.begin(), n, "밯");
    auto [sub, left, right] = place(*t); Cells cells;
    for (auto& [at, ch] : sub) cells[{at.first + 1, at.second + left}] = ch;
    cells[{0, 0}] = "아"; cells[{0, left}] = "우";
    string code; int y = 0, x = 0;
    for (auto& [at, ch] : cells) {
        for (; y < at.first; y++) { code += "\n"; x = 0; }
        for (; x < at.second; x++) code += " ";
        code += ch; x++;
    }
    return code;
}
int main(int argc, char** argv) {
    int count = argc > 1 ? atoi(argv[1]) : 2, big = argc > 2 ? atoi(argv[2]) : 1;
    vector<pair<string, string>> table;
    auto text = [](const vector<int>& v) { string s; for (int x : v) s += to_string(x) + "\n"; return s; };
    for (int n = 1; n <= count; n++) {                            // 서로 다른 수 n개를 늘어놓는 모든 방법
        vector<int> nums; function<void()> rec = [&] {
            if ((int)nums.size() == n) { auto s = nums; sort(s.begin(), s.end()); table.push_back({to_string(n) + "\n" + text(nums), text(s)}); return; }
            for (int v = -big; v <= big; v++) if (find(nums.begin(), nums.end(), v) == nums.end()) { nums.push_back(v); rec(); nums.pop_back(); }
        };
        rec();
    }
    string code = build(table); ofstream("tree6.aheui") << code << "\n";
    for (auto& [in, out] : table) if (aheui::run(code, in).out != out) { cout << "틀렸다:\n" << in; return 1; }
    set<string> kinds; int letters = 0;
    for (auto& row : aheui::letters(code)) for (int cp : row) if (int k = cp - 0xAC00; k >= 0) { letters++; kinds.insert(aheui::utf8(0xAC00 + k / 588 * 588 + k % 28)); }
    kinds.erase("아");
    cout << "입력 " << table.size() << "가지를 모두 맞혔다. 쓴 명령 " << kinds.size() << "가지:";
    for (auto& s : kinds) cout << " " << s;
    cout << ". 한글 " << letters << "자\n";
}
