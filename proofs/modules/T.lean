import Aheui
open Aheui
def src := "애뿌벙발다뭏뺘우차\n손야쎤쑨허샫쓔쓔병\n져수뽀퍼뭉쎧 셔토".toList
def go (xs : List Int) := (eval id (rows src) 200000 start (mem0 xs)).map String.ofList
#eval go [5]
#eval go [3,-1,2]
#eval go [10,-7,0,1000,-1000,42,8]
#eval (text (sort [10,-7,0,1000,-1000,42,8])).asString
#eval hangulCount src
#eval src.map opOf
