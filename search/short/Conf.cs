using static Ops;
public sealed class Conf {              // 실행 상태
    public const int CAP=512;
    public long[][] S=new long[8][]; public int[] Lo=new int[8], Hi=new int[8]; // 스택: [0,Hi) 위쪽이 끝. 큐: [Lo,Hi) 앞이 Lo
    public long Last, Big; public int Sel, In, Out; public int Cell, Mode, Src, Steps; // Mode -1: 기본, 0..7: 나갈 방향이 정해짐
    public Conf(){ for(int i=0;i<8;i++) S[i]=new long[CAP]; }
    public void Room(int i){ if(Hi[i]<S[i].Length) return; int lo=Lo[i],n=Hi[i]-lo; if(lo>S[i].Length/2){ Array.Copy(S[i],lo,S[i],0,n); Lo[i]=0; Hi[i]=n; } else Array.Resize(ref S[i],S[i].Length*2); }
    public void Reset(){ Array.Clear(Lo); Array.Clear(Hi); Last=0;Big=0;Sel=0;In=0;Out=0;Steps=0; Mode=-1; }
    public void CopyFrom(Conf o){ for(int i=0;i<8;i++){ int lo=i==Q?o.Lo[i]:0,n=o.Hi[i]-lo; if(n>0){ if(S[i].Length<n) S[i]=new long[Math.Max(n,o.S[i].Length)]; Array.Copy(o.S[i],lo,S[i],0,n);} Lo[i]=0; Hi[i]=n; }
        Last=o.Last;Big=o.Big;Sel=o.Sel;In=o.In;Out=o.Out;Cell=o.Cell;Mode=o.Mode;Src=o.Src;Steps=o.Steps; }
}
public sealed class Stats { public long Nodes,Leaves,Hold,Surv,Wrong,Stuck,Loop,Halted,Mem,Slow; public void Add(Stats o){Mem+=o.Mem;Slow+=o.Slow;Nodes+=o.Nodes;Leaves+=o.Leaves;Hold+=o.Hold;Surv+=o.Surv;Wrong+=o.Wrong;Stuck+=o.Stuck;Loop+=o.Loop;Halted+=o.Halted;} }
