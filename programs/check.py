"""검사기: 아희 코드와 옮긴 코드가 같은 비교를 같은 차례로 하고 같은 답을 내는지 본다
사용: python3 check.py [시험 횟수]
"""
import random, sys
import aheui, sort1, sort2, sort3

PAIRS = [("sort23.aheui", sort1, False), ("sort23_boj.aheui", sort2, True), ("sort24_boj.aheui", sort3, True), ("sort22.aheui", sort3, True), ("sort21.aheui", sort3, False), ("sort21_boj.aheui", sort2, False)]


def tests(count):
    rng = random.Random(2750)
    yield from ([5], [0], [-1000, 1000], [0, 1], [1, 0], [3, 0, -3], list(range(-6, 6)), list(range(6, -6, -1)))
    for _ in range(count):
        big = rng.choice([3, 10, 1000])
        yield rng.sample(range(-big, big + 1), rng.randint(1, min(30, 2 * big + 1)))


def main(count):
    for name, module, both in PAIRS:
        code = open(name, encoding="utf-8").read()
        done = compared = 0
        for nums in tests(count):
            data = "".join(f"{v}\n" for v in [len(nums), *nums])
            seen, mine = [], []
            def watch(m, op):
                q = m.store[m.sel]
                if op == "ㅈ" and len(q) > 1: seen.append((q[-2], q[-1]))
            text, status, _ = aheui.run(code, data, watch=watch)
            module.ge = lambda b, a: (mine.append((b, a)), b >= a)[1]
            answer = "".join(f"{v}\n" for v in sorted(nums))
            assert text == module.solve(data) == answer and status == 0 and seen == mine, nums
            if both: assert aheui.run(code, data, old=True)[:2] == (answer, 0), nums
            done += 1; compared += len(seen)
        print(f"{name}: 입력 {done}개에서 답과 비교 순서가 모두 같다 (비교 {compared}번)" + (", 옛 판의 크기 세기로도 옳다" if both else ""))


if __name__ == "__main__":
    main(int(sys.argv[1]) if len(sys.argv) > 1 else 300)
