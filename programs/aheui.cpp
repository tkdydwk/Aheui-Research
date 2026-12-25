// 빌드: g++ -O2 -std=c++20 -o aheui aheui.cpp
// 사용: ./aheui 코드.aheui [--old] [--steps] < 입력
#include "aheui.hpp"
int main(int argc, char** argv) {
    std::string name; bool old = false, steps = false;
    for (int i = 1; i < argc; i++) {
        std::string a = argv[i];
        if (a == "--old") old = true; else if (a == "--steps") steps = true; else name = a;
    }
    auto res = aheui::run(aheui::slurp(name), aheui::slurp(std::cin), old);
    std::cout << res.out;
    if (steps) std::cerr << "명령 " << res.steps << "개\n";
    return res.code;
}
