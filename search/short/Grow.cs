// `same` 이 적은 제어 그래프와 저장 내용만 읽어, 입력이 끝난 뒤의 큐 실행을 그대로 돌린다. 탐색기와 코드를 공유하지 않는다.
public static class Grow { const int CAP=1<<24; static long lim;
    public static int Main(string[] a){ var L=File.ReadAllLines(a[1]); lim=long.Parse(a[2])*100_000_000; var r=new string[L.Length]; // grow 키파일 걸음한도(억) 스레드수
        Parallel.For(0,L.Length,new ParallelOptions{MaxDegreeOfParallelism=int.Parse(a[3])},i=>{ r[i]=Run(L[i].Split('\t')[1]); lock(L) Console.WriteLine($"{i}\t{r[i]}"); });
        foreach(var k in r.GroupBy(x=>x.Split(' ')[0]).OrderBy(x=>x.Key)) Console.WriteLine($"# {k.Key} {k.Count()}개"); return 0; }
static string Run(string key){ int bar=key.IndexOf('|'); string g=key[(key.IndexOf(':')+1)..bar], q=key[(bar+1)..]; if(q[0]!='6'||q.StartsWith("6;")) return "큐아님"; var S=g.TrimEnd('/').Split('/'); int n=S.Length; var op=new int[n]; var ok=new int[n]; var no=new int[n];
    for(int i=0;i<n;i++){ var p=S[i].Split(','); ulong d=Convert.ToUInt64(p[0],16); op[i]=d==0x300?100:System.Numerics.BitOperations.PopCount(d)==1?System.Numerics.BitOperations.TrailingZeroCount(d):-1; // 100: ㅊ 이나 ㅃ, 값이 0 이 아니면 하는 일이 같다
        int T(string x)=>x=="?"?-1:int.Parse(x); ok[i]=T(p[1]); no[i]=p.Length>2?T(p[2]):-1; }
    var b=new long[CAP*2]; int M=CAP*2-1; long lo=CAP,hi=CAP; foreach(var x in q[1..].Split(' ',StringSplitOptions.RemoveEmptyEntries)) b[hi++&M]=long.Parse(x); int s=0; long peak=0; var log="";
    for(long t=0;t<lim;t++){ long c=hi-lo; if(c>=CAP) return $"메모리한계 {t:N0}걸음 {log}"; if(c>=peak*4&&c>1000){ peak=c; log+=$" {c}@{t:N0}"; }
        int o=op[s]; bool f=false; switch(o){ case 13: b[hi++&M]=-1; break; case 14: if(c<1) f=true; else { long a=b[lo&M]; b[--lo&M]=a; } break; case 9: if(c<1) f=true; else lo++; break; case 100: if(c<1) f=true; else if(b[lo++&M]==0) return $"갈림길 {t}걸음"; break; case 8: if(c<1) f=true; else f=b[lo++&M]==0; break;
            case 2: case 3: case 4: if(c<2) f=true; else { long a=b[lo++&M],e=b[lo++&M]; b[hi++&M]=o==2?e+a:o==3?e*a:e-a; } break; case 5: case 6: if(c<2) f=true; else { long a=b[lo++&M],e=b[lo++&M]; if(a==0) return $"0으로나눔 {t}걸음"; long u=a==-1?unchecked(-e):e/a,w=a==-1?0:e%a; if(w!=0&&(w<0)!=(a<0)){ u--; w+=a; } b[hi++&M]=o==5?u:w; } break; case 7: if(c<2) f=true; else { long a=b[lo++&M],e=b[lo++&M]; b[hi++&M]=e>=a?1:0; } break; default: return $"모르는 명령 {o} 상태 {s} {t}걸음"; }
        s=f?no[s]:ok[s]; if(s<0) return $"정해지지 않은 출구 {t}걸음"; }
    return $"아직 {hi-lo}개 {log}"; } }
