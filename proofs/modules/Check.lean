import Lower
/-! 의미론이 실제 풀이를 제대로 실행하는지 확인 (하한 증명과는 별개의 점검) -/
open Aheui
def code25 : List Char := "손썬빌다맿숳붕뻐\n뺘벙쑨해 쏘싸챠시\n저뿌퍼뭉쎻서 투".toList
def out25 (xs : List Int) : Option (List Char) := eval id (rows code25) 300000 start (mem0 xs)
def perms : List Int → List (List Int)
  | [] => [[]]
  | x :: xs => (perms xs).flatMap fun p => (List.range (p.length+1)).map fun i => p.take i ++ x :: p.drop i
def good (xs : List Int) : Bool := out25 xs == some (text (sort xs))
#eval hangulCount code25
#eval ((perms [0]).all good, (perms [3,-1]).all good, (perms [5,0,-7]).all good, (perms [10,-10,0,1000]).all good, (perms [1,2,3,-4,-1000]).all good)
#eval (perms [1,2,3,-4,-1000]).length
#eval good [12,-7,3,900,-1000,1000,0,5,8,-2,77,-300,42,10,9]
