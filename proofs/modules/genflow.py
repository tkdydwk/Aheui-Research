# genflow.py grid chart tab X y title -> Lean flow-chart section (types NX, nodes y0.., opX, nxX, lvX, FX, tabX, codeX)
import sys
grid,chart,tab,X,y,title=sys.argv[1:7]
ops={'다':'.add','산':'.sel .S','자':'.cmp','타':'.sub','방':'.read','차':'.br','빠':'.dup','싸':'.mov .A','싼':'.mov .S','사':'.sel .A','샇':'.sel .P','쌓':'.mov .P','파':'.swap','망':'.pnum','발':'.push5','하':'.halt','맣':'.pchr'}
ON=['방','빠','파','마','바','반','받','다','타','자','차','따','나','라','사','산','삳','상','샇','싸','싼','싿','쌍','쌓','망','맣','밟','하','아','밤','발','밦','밝','밣']
a=list(map(int,open(chart).read().split())); n=a[0]
ch=[(a[1+3*i],a[2+3*i],a[3+3*i]) for i in range(n)]
op='\n'.join(f'  | {y}{i} => {ops[ON[o]]}' for i,(o,f,r) in enumerate(ch))
nx=[];lv=[]
for i,(o,f,r) in enumerate(ch):
    F=f if f>=0 else (r if r>=0 else i); R=r if r>=0 else (f if f>=0 else i)
    nx.append(f'  | {y}{i}, true => {y}{F} | {y}{i}, false => {y}{R}')
    lv.append(f'  | {y}{i}, true => {"true" if f>=0 else "false"} | {y}{i}, false => {"true" if r>=0 else "false"}')
t=open(tab).read().split('\n',1)[1].strip().replace(', m',f', {y}')
g=open(grid).read().strip('\n').split('\n')
code=",'\\n',\n   ".join(','.join(f"'{c}'" for c in row) for row in g)
nl='\n'
print(f'''import D2
/-!
  # {title}
  {' / '.join(g)}
-/
namespace Aheui

def code{X} : List Char :=
  [{code}]

inductive N{X} where
  | {' | '.join(f'{y}{i}' for i in range(n))}
  deriving DecidableEq, Repr
open N{X}

def op{X} : N{X} → AOp
{op}

def nx{X} : N{X} → Bool → N{X}
{nl.join(nx)}

def lv{X} : N{X} → Bool → Bool
{nl.join(lv)}

def F{X} : Flow := ⟨N{X}, {y}0, op{X}, nx{X}, lv{X}⟩
instance : DecidableEq F{X}.N := inferInstanceAs (DecidableEq N{X})

def tab{X} : List (Ctl × N{X}) :=
  [{t}]

theorem code{X}_impl : FImpl F{X} code{X} (fun k p => (k, p) ∈ tab{X}) :=
  tbl_impl (F := F{X}) (by decide +kernel) (by decide +kernel)

end Aheui''')
