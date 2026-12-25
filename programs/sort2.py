"""코드 2 (sort23_boj.aheui)을 그대로 옮긴 것.  A = 기본 스택, P = 통로.  ㄴ 스택은 비교할 때만 쓴다"""
import sys


def ge(b, a):                    # 자 : 먼저 넣은 b가 나중에 넣은 a 이상인가
    return b >= a


def swap(A):                     # 파
    A[-1], A[-2] = A[-2], A[-1]


def solve(data):
    nums = iter(map(int, data.split()))
    A, P, out = [], [], []
    c = next(nums)
    while c:                     # 읽기 : c - (c >= c) = c - 1
        c -= ge(c, c)
        A.append(next(nums))
    A.append(c)                  # 다 쓴 카운터 0이 더미가 된다
    while True:
        P.append(A.pop())        # 더미를 치운다
        if not A: break          # 망이 실패하고 하로 끝난다
        while len(A) > 1:        # 고르기 : 파가 실패할 때까지
            swap(A)
            if A[-1] == 0:       # 카운터 검사 칸을 지나다가 0에 걸리면
                while P: A.append(P.pop())   # 모두 되돌리고
                P.append(A.pop())            # 처음부터 다시 고른다
                continue
            while True:
                x = A[-1]
                swap(A)
                if not ge(x, A[-1]): break
            P.append(A.pop())    # 큰 쪽을 통로로 보낸다
        out.append(f"{A.pop()}\n")
        while P: A.append(P.pop())   # 되돌리면 더미가 다시 맨 위로 온다
    return "".join(out)


if __name__ == "__main__":
    print(solve(sys.stdin.read()), end="")
