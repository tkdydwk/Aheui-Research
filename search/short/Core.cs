// 아희 짧은 코드 전수 탐색: 공통 정의 (의미론은 proofs/AheuiSort.lean 의 정의를 따른다)
public static class Ops {
    public const int NOP=0,HALT=1,ADD=2,MUL=3,SUB=4,DIV=5,MOD=6,CMP=7,BR=8,POP=9,PNUM=10,PCHR=11,RNUM=12,RCHR=13,DUP=14,SWAP=15;
    public const int PUSH=16; // PUSH+k, k in 0..9
    public const int SEL=32;  // SEL+id   (id 0..5 스택, 6 큐, 7 통로)
    public const int MOV=40;
    public const int Q=6, P=7, MAXST=6;
    public static bool CanFail(int o)=> o>=ADD && o<=PCHR || o==DUP || o==SWAP || o>=MOV;
    public static string Name(int o)=> o<0?"?": o>=MOV?"mov"+(o-MOV): o>=SEL?"sel"+(o-SEL): o>=PUSH?"push"+(o-PUSH):
        new[]{"nop","halt","add","mul","sub","div","mod","cmp","br","pop","pnum","pchr","rnum","rchr","dup","swap"}[o];
}
// 방향표: 0 오른1 1 왼1 2 위1 3 아래1, +4 = 두 칸
public sealed class Shape {
    public int[] Len; public int H, N, Mc; public int[] R, C; public int[,] Next; public int Start; public const int StartLab=3;
    public static int Rev(int l)=> l^1;
    public Shape(int[] len) {
        Len=len; H=len.Length; Mc=len.Max(); N=len.Sum(); R=new int[N]; C=new int[N];
        var id=new Dictionary<(int,int),int>(); int k=0;
        for(int r=0;r<H;r++) for(int c=0;c<len[r];c++){ R[k]=r;C[k]=c;id[(r,c)]=k++; }
        Next=new int[N,8];
        for(int i=0;i<N;i++) for(int l=0;l<8;l++) Next[i,l]=Walk(id,Adv(R[i],C[i],l),l);
        Start=Walk(id,(0,0),StartLab);
    }
    int Walk(Dictionary<(int,int),int> id,(int,int) p,int l){ for(int t=0;t<4*(H+2)*(Mc+3);t++){ if(id.TryGetValue(p,out int j)) return j; p=Adv(p.Item1,p.Item2,l);} return -1; }
    int RowLen(int r)=> r<H?Len[r]:0;
    public (int,int) Adv(int r,int c,int l){
        int s=l>=4?2:1;
        switch(l&3){
            case 0: return (r, Mc<c+s?0:c+s);
            case 1: return (r, c<s?Math.Max(0,RowLen(r)-1):c-s);
            case 3: { if(H<=r+s){ int i=0; while(i<H && !(c<Len[i])) i++; return (i,c);} return (r+s,c); }
            default:{ if(r<s){ int i=0; while(i<H && !(c<Len[H-1-i])) i++; return (Math.Max(0,H-1-i),c);} return (r-s,c); }
        }
    }
    public override string ToString()=> string.Join(",",Len);
    // 줄바꿈까지 total 글자인 모양 전부
    public static IEnumerable<int[]> All(int total,int minCells){
        for(int h=1;total-(h-1)>=minCells;h++) foreach(var x in Comp(total-(h-1),h)) yield return x; }
    static IEnumerable<int[]> Comp(int n,int h){ if(h==1){ yield return new[]{n}; yield break; }
        for(int a=n;a>=0;a--) foreach(var t in Comp(n-a,h-1)) { var z=new int[h]; z[0]=a; Array.Copy(t,0,z,1,h-1); yield return z; } }
}
public sealed class Test { public char[] In, Out; public string Name; public int MinIn;
    // 마지막 수를 읽기 전에는 첫 출력 글자를 정할 수 없다 (마지막 수가 음수일 수도 있고 아닐 수도 있으므로). 그 전의 출력은 틀린 것으로 본다.
    public static Test Sort(params int[] xs){ var t=Sort0(xs); if(xs.Length==1||xs.Take(xs.Length-1).Min()>=0) t.MinIn=t.In.Length-xs[^1].ToString().Length; return t; }
    static Test Sort0(int[] xs){ var s=xs.OrderBy(v=>v).ToArray(); return new Test{ Name="["+string.Join(",",xs)+"]",
        In=(xs.Length+"\n"+string.Concat(xs.Select(v=>v+"\n"))).ToCharArray(), Out=string.Concat(s.Select(v=>v+"\n")).ToCharArray()}; } }
