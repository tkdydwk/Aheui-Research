// 빌드: g++ -O2 -std=c++20 -o flowchart flowchart.cpp      사용: ./flowchart 코드.aheui
#include "flowchart.hpp"
int main(int, char** argv) {
    using namespace std;
    string source = aheui::slurp(string(argv[1])); auto c = chart::trim(chart::extract(source), chart::cases());
    if (!c) { cout << "시험 입력을 정렬하지 못하는 흐름도다\n"; return 1; }
    int letters = 0, arrows = 0; set<int> ops;
    for (auto& row : aheui::parse(source)) for (auto& cell : row) letters += cell.op >= 0;
    for (auto& [op, yes, no] : *c) { arrows += (yes >= 0) + (no >= 0); ops.insert(op); }
    cout << "글자 " << letters << "개, 노드 " << c->size() << "개, 갈래 " << arrows << "개, 서로 다른 명령 " << ops.size() << "가지\n";
    chart::print(*c);
}
