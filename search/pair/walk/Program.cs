// `다` 만 쓰는 7자 코드: 숫자를 잃지 않고 도는 순환은 어떤 것인가? 설명은 ../README.md.
// `타` 의 탐색(search/lossless)과 비행을 세는 부분은 같고, 큐의 값과 갈래를 닫는 조건이 다르다.
using System.Numerics;
using System.Text;

if (args.Length < 2) { Console.WriteLine("walk <첫 줄> <읽은 글자 수> [점검할 초] [걸음 한도]"); return; }
Console.OutputEncoding = Encoding.UTF8;
int check = args.Length > 2 ? int.Parse(args[2]) : 0, limit = args.Length > 3 ? int.Parse(args[3]) : 400, read = int.Parse(args[1]);
var lines = Lines.Build(); Flights.Init(lines); Search.Check = check > 0;
long nodes = 0, alive = 0;
for (int m = 0; m < 32; m++) {
  var s = new Search(args[0], read, limit); s.Run(m); nodes += s.Nodes; alive += s.Alive;
  if (args.Length > 4) Console.WriteLine($"정해진 모음 {string.Concat("ㅊ밯타ㅃ상".Where((_, i) => (m >> i & 1) == 1)).PadRight(5, '-')} 갈래 {s.Nodes,9:N0} 살아남음 {s.Alive} 걸음 {s.MaxDepth} 읽음 {s.MaxRead} 상수 {s.MaxConst} {System.Diagnostics.Process.GetCurrentProcess().TotalProcessorTime.TotalSeconds:0}s");
}
Console.WriteLine($"합계 갈래 {nodes:N0} 살아남음 {alive} 큰핵 {Search.Big} 잃음 {string.Join(" ",Search.Cnt.Select((x,i)=>(x,i)).Where(t=>t.x>0).Select(t=>$"{t.i}:{t.x}"))}"); Console.WriteLine($"ㅊ없음 {Search.Close0} S {Search.CloseS} (읽음 {Search.RS} 걸음 {Search.DS}) 짝 {Search.ClosePair} (읽음 {Search.RP} 걸음 {Search.DP}) 잃음 읽음 {Search.RL} 걸음 {Search.DL} {System.Diagnostics.Process.GetCurrentProcess().TotalProcessorTime.TotalSeconds:0}s"); File.WriteAllLines($"pair{args[0]}_{args[1]}.txt", Search.Pair.OrderBy(x => x, StringComparer.Ordinal)); File.WriteAllLines($"left{args[0]}_{args[1]}.txt", Search.Left.OrderBy(x => x, StringComparer.Ordinal));
if (check > 0) {
  Console.WriteLine($"점검: ㅃ타ㅃ 규칙에 어긋나는 배치 {DadRule.Broken(lines)}");
  var g = new Random(1); var sw = System.Diagnostics.Stopwatch.StartNew();
  while (sw.ElapsedMilliseconds < 1000L * check) for (int i = 0; i < 1000; i++) new Search(args[0], read, 1600).Concrete(lines, g);
  Console.WriteLine($"점검: 무작위 배치 {Search.Runs:N0} 걸음 {Search.Seen:N0} 빠진 명령열 {Search.Miss}");
}

/// 가로줄(세로줄) 하나의 가능한 모양: 다섯 칸이 어느 줄에 어떤 순서와 홀짝으로 놓이는가. 칸마다 네 방식의 이동이 가는 칸을 적는다.
static class Lines {
  public const int N = 5;
  // a[칸*4 + 방식]: 방식 0 앞 한 칸, 1 뒤 한 칸, 2 앞 두 칸, 3 뒤 두 칸. -1 은 아무 칸도 만나지 못함
  public static List<int[]> Build() {
    var parts = new List<int[][]>(); var cur = new List<List<int>>();
    void Place(int i) {
      if (i == N) { parts.Add(cur.Select(l => l.ToArray()).ToArray()); return; }
      for (int k = 0; k < cur.Count; k++) for (int p = 0; p <= cur[k].Count; p++) { cur[k].Insert(p, i); Place(i + 1); cur[k].RemoveAt(p); }
      cur.Add(new() { i }); Place(i + 1); cur.RemoveAt(cur.Count - 1);
    }
    Place(0);
    var seen = new HashSet<string>(); var res = new List<int[]>();
    foreach (var ls in parts) for (int par = 0; par < 1 << N; par++) for (int wrap = 0; wrap < 1 << (2 * ls.Length); wrap++) {
      var a = new int[N * 4]; Array.Fill(a, -1);
      for (int k = 0; k < ls.Length; k++) {
        var l = ls[k]; int m = l.Length; int Par(int c) => par >> c & 1;
        for (int j = 0; j < m; j++) {
          int c = l[j]; a[c * 4] = l[(j + 1) % m]; a[c * 4 + 1] = l[(j + m - 1) % m];
          // 두 칸 걸음: 같은 홀짝의 다음 칸. 끝을 넘어가면 홀짝이 바뀔 수 있다
          a[c * 4 + 2] = First(l.Skip(j + 1), Par(c), First(l, wrap >> 2 * k & 1, -1));
          a[c * 4 + 3] = First(l.Take(j).Reverse(), Par(c), First(l.Reverse(), wrap >> 2 * k + 1 & 1, -1));
        }
        int First(IEnumerable<int> xs, int p, int other) { foreach (int x in xs) if (Par(x) == p) return x; return other; }
      }
      if (seen.Add(string.Concat(a.Select(x => (char)(x + 66))))) res.Add(a);
    }
    return res;
  }
}

/// Search.Dad 규칙의 확인: 정해진 모음 칸 둘이 모두 ㅃ 타 ㅃ 를 지나 자기도 아니고 서로 다른 칸으로 가는 배치는 없다. ㅃ 과 타 를 함께 지나므로 둘은 같은 줄이다
static class DadRule {
  const int A = 2, D = 3, S = 4;
  public static int Broken(List<int[]> lines) {
    int bad = 0;
    foreach (int fixS in new[] { 0, 1 }) foreach (var a in lines) for (int b = 0; b < (fixS == 1 ? 2 : 4) * 2; b++) {
      int bounce = (b & 1) << A | (b >> 1 & 1) << D | (b >> 2 & 1) << S; if (fixS == 1 && (b & 4) != 0) continue;
      bool Fixed(int x) => x < 2 || (x == S && fixS == 1);
      var hits = new List<(int c, int t)>();
      for (int c = 0; c < 5; c++) if (Fixed(c)) for (int x = 0; x < 4; x++) {
        int sp = x >> 1, d = x & 1, cell = c; string w = ""; int t = -1;
        for (int g = 0; g < 12; g++) {
          cell = a[cell * 4 + 2 * sp + d]; if (cell < 0) break;
          if (Fixed(cell)) { t = cell; break; }
          d ^= bounce >> cell & 1; if (cell != S) w += "BRADS"[cell]; if (w.Length > 3) break;
        }
        if (t >= 0 && w == "DAD" && t != c) hits.Add((c, t));
      }
      foreach (var p in hits) foreach (var q in hits) if (p.c != q.c && p.t != q.t) bad++;
    }
    return bad;
  }
}

/// 비행: 한 칸에서 떠나 한 줄 위에서 정해지지 않은 모음(ㅡㅢㅣ 와 ㅐ 처럼 그대로 지나가는 모음)만 지나는 길. 이런 모음은 가로세로와 걸음 크기를 바꾸지 않으므로, 정해진 모음에 닿을 때까지 한 줄을 벗어나지 않는다.
/// 상태 0 은 떠나는 칸, Cell[s] 는 상태 s 의 칸, Nxt[2s+1] 과 Nxt[2s] 는 명령이 앞으로 갈 때와 뒤집을 때의 다음 상태, Fix[s] 는 정해진 모음(비행의 끝), P 와 Q 는 통과시키는 칸과 되돌리는 칸, V 는 지나는 칸 전부.
class Fl { public int[] Cell, Nxt; public bool[] Fix; public int P, Q, V; }
static class Flights {
  const int N = 5;
  static List<int[]> half = new();
  public static void Init(List<int[]> lines) {
    var seen = new HashSet<string>();
    foreach (var a in lines) for (int sp = 0; sp < 2; sp++) { var h = new int[N * 2]; for (int c = 0; c < N; c++) for (int d = 0; d < 2; d++) h[c * 2 + d] = a[c * 4 + 2 * sp + d]; if (seen.Add(string.Join(",", h))) half.Add(h); }
  }
  public static Fl[] Make(int fixedMask, int c) {
    var seen = new HashSet<string>(); var res = new List<Fl>();
    foreach (var h in half) for (int b = 0; b < 1 << N; b++) {
      if ((b & fixedMask) != 0) continue; // 고정 모음은 통과/반사가 없다
      var id = new Dictionary<int, int>(); var cell = new List<int>(); var fix = new List<bool>(); var nxt = new List<int>(); var st = new List<int>();
      int Get(int t, int d) { if (t < 0) return -1; bool f = (fixedMask >> t & 1) == 1; int key = f ? 100 + t : t * 2 + d; if (id.TryGetValue(key, out var v)) return v; id[key] = cell.Count; cell.Add(t); fix.Add(f); st.Add(d); return cell.Count - 1; }
      cell.Add(c); fix.Add((fixedMask >> c & 1) == 1); st.Add(0); if (!fix[0]) id[c * 2] = 0; // 고정 칸으로 돌아오면 따로 끝 상태
      for (int s = 0; s < cell.Count; s++) for (int f = 0; f < 2; f++) {
        if (s > 0 && fix[s]) { nxt.Add(-1); continue; }
        int d = st[s] ^ (f == 1 ? 0 : 1) ^ (!fix[s] ? b >> cell[s] & 1 : 0);
        int t = h[cell[s] * 2 + d];
        if ((fixedMask >> 4 & 1) == 0) for (int guard = 0; t == 4; t = h[t * 2 + d]) { d ^= b >> 4 & 1; if (++guard > 4) { t = -1; break; } } // 반사 모음의 상 은 지나가는 칸일 뿐이다
        nxt.Add(Get(t, d));
      }
      int P = 0, Q = 0; for (int s = 0; s < cell.Count; s++) if (!fix[s]) { if ((b >> cell[s] & 1) == 1) Q |= 1 << cell[s]; else P |= 1 << cell[s]; }
      if (seen.Add(string.Join(",", cell) + "|" + string.Join(",", nxt) + "|" + P)) res.Add(new Fl { P = P, Q = Q, Cell = cell.ToArray(), Nxt = nxt.ToArray(), Fix = fix.ToArray(), V = cell.Aggregate(0, (m, x) => m | 1 << x) });
    }
    return res.ToArray();
  }
}

sealed class El : IEquatable<El> { public readonly int[] V; public readonly long[] K; public readonly long C; // 변수 번호(오름차순)와 계수
  public El(int[] v, long[] k, long c) { V = v; K = k; C = c; }
  public bool Equals(El o) => ReferenceEquals(this, o) || (o is not null && C == o.C && V.AsSpan().SequenceEqual(o.V) && K.AsSpan().SequenceEqual(o.K));
  public override bool Equals(object o) => Equals(o as El); public override int GetHashCode() => HashCode.Combine(V.Length, C);
  public static bool operator ==(El a, El b) => a.Equals(b); public static bool operator !=(El a, El b) => !a.Equals(b);
  public static El Add(El a, El b) { var v = new List<int>(); var k = new List<long>(); int i = 0, j = 0; while (i < a.V.Length || j < b.V.Length) { if (j == b.V.Length || (i < a.V.Length && a.V[i] < b.V[j])) { v.Add(a.V[i]); k.Add(a.K[i++]); } else if (i == a.V.Length || b.V[j] < a.V[i]) { v.Add(b.V[j]); k.Add(b.K[j++]); } else { v.Add(a.V[i]); k.Add(a.K[i++] + b.K[j++]); } } return new El(v.ToArray(), k.ToArray(), a.C + b.C); }
}
/// 큐의 식들이 모두 0 이 되는 작은 변화가 있는가 (유리수 핵, 한 번에 한 차원씩 생긴다)
static class Loss {
  public static long Small(El[] q, int first, bool[] free, int read) {
    var id = new Dictionary<int, int>(); for (int i = first; i < read; i++) if (free[i]) id[i] = id.Count; int n = id.Count; if (n == 0) return 0;
    var rows = new List<BigInteger[]>(); var piv = new List<int>(); El last = null;
    foreach (var e in q) { if (e.V.Length == 0 || (last is not null && e == last)) continue; last = e; if (rows.Count == n) return 0;
      var x = new BigInteger[n]; for (int i = 0; i < e.V.Length; i++) x[id[e.V[i]]] = e.K[i];
      for (int r = 0; r < rows.Count; r++) if (!x[piv[r]].IsZero) { var a = rows[r][piv[r]]; var b = x[piv[r]]; for (int j = 0; j < n; j++) x[j] = x[j] * a - rows[r][j] * b; Norm(x); }
      int p = Array.FindIndex(x, z => !z.IsZero); if (p < 0) continue;
      for (int r = 0; r < rows.Count; r++) if (!rows[r][p].IsZero) { var a = x[p]; var b = rows[r][p]; for (int j = 0; j < n; j++) rows[r][j] = rows[r][j] * a - x[j] * b; Norm(rows[r]); }
      rows.Add(x); piv.Add(p); }
    if (rows.Count == n) return 0; long best = long.MaxValue;
    var ker = new List<BigInteger[]>();
    for (int f = 0; f < n; f++) { if (piv.Contains(f)) continue; BigInteger L = 1; for (int r = 0; r < rows.Count; r++) { if (rows[r][f].IsZero) continue; var d = BigInteger.Abs(rows[r][piv[r]]); L = L / BigInteger.GreatestCommonDivisor(L, d) * d; }
      var w = new BigInteger[n]; w[f] = L; for (int r = 0; r < rows.Count; r++) if (!rows[r][f].IsZero) w[piv[r]] = -(L * rows[r][f] / rows[r][piv[r]]); Norm(w); ker.Add(w); }
    if (ker.Count > 1) Reduce(ker);
    foreach (var w in ker) { var m = w.Max(z => BigInteger.Abs(z)); if (m < best) best = (long)m; }
    return best;
  }
  // 짝끼리 줄이기를 되풀이한다 (간단한 격자 줄이기)
  static void Reduce(List<BigInteger[]> b) {
    BigInteger Dot(BigInteger[] x, BigInteger[] y) { BigInteger t = 0; for (int i = 0; i < x.Length; i++) t += x[i] * y[i]; return t; }
    bool go = true; for (int it = 0; it < 200 && go; it++) { go = false;
      for (int i = 0; i < b.Count; i++) for (int j = 0; j < b.Count; j++) if (i != j) { var d = Dot(b[j], b[j]); var t = Dot(b[i], b[j]); var k = BigInteger.Divide(2 * BigInteger.Abs(t) + d, 2 * d); if (k.IsZero) continue; if (t.Sign < 0) k = -k; if (2 * BigInteger.Abs(t) == d) continue;
        for (int l = 0; l < b[i].Length; l++) b[i][l] -= k * b[j][l]; go = true; } }
  }
  static void Norm(BigInteger[] x) { BigInteger g = 0; foreach (var z in x) if (!z.IsZero) { g = BigInteger.GreatestCommonDivisor(g, z); if (g.IsOne) return; } if (g > 1) for (int i = 0; i < x.Length; i++) x[i] /= g; }
}

class Search {
  const int B = 0, R = 1, A = 2, D = 3, S = 4, N = 5;
  public long Nodes, Alive; public int MaxRead, MaxDepth, MaxAvoid; public long MaxConst;
  readonly string input; readonly bool[] free; readonly int first, limit; int epochs, mask;
  readonly Fl[][] fl = new Fl[N][]; readonly (int f, int s)[][] alive = new (int, int)[N][]; // 떠나는 칸마다 아직 가능한 비행
  Fl[] fl0; (int f, int s)[] alive0;
  record struct Past(int H, int O, int Nc, int Nx, int Bad, int Reads, int Shorts, int[] Al, int Cell, int E, (int f, int s)[] Cur, int Read, int Epoch, int Copies, El[] Queue, bool Short, bool Fwd);
  readonly Past[] past; readonly char[] word;
  public Search(string head, int read, int limit) {
    first = read; this.limit = limit; past = new Past[limit + 1]; word = new char[limit + 1];
    var sb = new StringBuilder(head + "\n"); while (sb.Length < limit + 10) sb.Append("234\n");
    input = sb.ToString(); free = input.Select((ch, i) => i > head.Length && ch != '\n').ToArray();
  }
  public static bool Check; public static HashSet<ulong> Words = new(); readonly ulong[] wh = new ulong[5000];
  static ulong Mix(ulong h, int c) => BitOperations.RotateLeft(h * 0x9E3779B97F4A7C15UL, 23) ^ (ulong)(c + 1) * 0xD6E8FEB86659FD93UL;
  public static long Seen, Miss, Runs;
  /// 서로 다른 두 칸이 같은 가로줄이면서 같은 세로줄일 수는 없다. 앞으로 한 칸씩 가는 순환이 한 줄이다
  static bool Real(int[] h, int[] v) {
    static int Line(int[] a, int c) { int m = 0; for (int t = c; (m >> t & 1) == 0; t = a[t * 4]) m |= 1 << t; return m; }
    for (int c = 0; c < N; c++) if ((Line(h, c) & Line(v, c)) != 1 << c) return false;
    return true;
  }
  /// 구체적인 배치 하나를 그대로 실행하며 명령열이 탐색에 있었는지 본다
  public void Concrete(List<int[]> L, Random g) {
    int[] h, v; do { h = L[g.Next(L.Count)]; v = L[g.Next(L.Count)]; } while (!Real(h, v)); var kind = new int[N]; var ex = new int[N]; mask = 0;
    for (int c = 0; c < N; c++) { kind[c] = g.Next(2) == 0 ? 0 : g.Next(1, 5); ex[c] = g.Next(8); if (kind[c] == 0) mask |= 1 << c; }
    int T(int c, int x) => ((x & 1) == 0 ? h : v)[c * 4 + ((x & 3) >> 1) + 2 * (x >> 2)];
    int cell = R, port = kind[R] == 0 ? -1 : g.Next(8), read = first; var q = Array.Empty<El>(); ulong w = (ulong)mask; Runs++; bool sf = kind[S] == 0;
    var hist = new List<(int st, int read, int copies, int len, bool sh, El[] q, int ep)>(); int ep = 0;
    for (int step = 0; step < 1500; step++) {
      int copies = 0; while (copies < q.Length && q[copies] == q[0]) copies++;
      int st = cell * 9 + port + 1; bool sh = cell == A && q.Length < 2, alone = sh;
      if (cell != S || sf) { w = Mix(w, cell); }
      for (int z = hist.Count - 1; z >= 0 && (hist[z].read == read || hist[z].ep == ep); z--) {
        var p = hist[z]; if (p.sh) alone = true; if (p.st != st) continue;
        if (p.read == read && p.q.AsSpan().SequenceEqual(q)) goto end;
        if (q.Length > 0 && p.ep == ep && p.copies <= copies && !alone && (p.len > p.copies || q[0].V.Length > 0 || (p.read == read && q.Length == copies))) goto end;
      }
      if (cell != S || sf) { Seen++; if (!Words.Contains(w)) { Miss++; break; } }
      hist.Add((st, read, copies, q.Length, sh, q, ep));
      if ((cell == B && copies == 1) || (cell == A && q.Length >= 2 && copies <= 2) || (cell == R && q.Length == 0)) ep++;
      var q2 = Exec(cell, q, ref read, out bool fwd, out _);
      if (q2 == null || q2.Length == 0) break;
      int x; if (kind[cell] == 0) x = fwd ? ex[cell] : ex[cell] ^ 2;
      else { int d = port & 3; bool keep = kind[cell] == 4 || (kind[cell] == 1 && d % 2 == 0) || (kind[cell] == 3 && d % 2 == 1); x = (port & 4) | (keep == fwd ? d : d ^ 2); }
      int t = T(cell, x); if (t < 0) break;
      cell = t; port = kind[t] == 0 ? -1 : x; q = q2;
    }
    end:;
  }
  /// 반사 모음이 아닌 칸의 집합 m 마다 따로 센다
  public void Run(int m) {
    mask = m; wh[0] = (ulong)m; for (int c = 0; c < N; c++) if ((m >> c & 1) == 1) { fl[c] = Flights.Make(m, c); alive[c] = fl[c].Select((_, i) => (i, 0)).ToArray(); }
    if ((m >> R & 1) == 1) Walk(0, R, -1, null, Array.Empty<El>(), first, 0);
    else { fl0 = Flights.Make(m, R); alive0 = fl0.Select((_, i) => (i, 0)).ToArray(); Walk(0, R, 5, alive0, Array.Empty<El>(), first, 0); }
  }

  /// 명령 하나. 잃으면 null, 아니면 새 큐. fwd: 모음 방향으로 가는가. moved: 자유 글자를 뒤로 옮겼는가
  El[] Exec(int c, El[] q, ref int read, out bool fwd, out bool moved) {
    fwd = true; moved = false;
    switch (c) {
      case S: return q;
      case R: { var e = free[read] ? new El([read], [1], 0) : new El([], [], input[read]); read++; return [.. q, e]; }
      case D: if (q.Length == 0) { fwd = false; return q; } return [q[0], .. q];
      case B: {
        if (q.Length == 0) { fwd = false; return q; }
        var rest = q[1..]; if (q[0].V.Length > 0 && (rest.Length == 0 || rest[0] != q[0])) { long z = Loss.Small(rest, first, free, read); if (z > 0 && z <= Lim) { Cnt[z]++; return null; } if (z > 0) Big++; }
        return rest;
      }
      default: {
        if (q.Length < 2) { fwd = false; return q; }
        var a = q[0]; var b = q[1]; El[] rest = [.. q[2..], El.Add(a, b)];
        if (a.V.Length + b.V.Length > 0 && !(a == b)) { long z = Loss.Small(rest, first, free, read); if (z > 0 && z <= Lim) { Cnt[z]++; return null; } if (z > 0) Big++; }
        return rest;
      }
    }
  }
  public static long Lim = 4, Big; public static long[] Cnt = new long[1000];
  public static HashSet<string> Left = new();

  /// 가로줄과 세로줄은 한 칸에서만 만난다: 두 비행이 두 칸을 함께 지나면 같은 줄이고, 그러면 어느 칸에서든 통과하는지 되돌리는지가 같다
  bool Clash() {
    Span<int> P = stackalloc int[6], Q = stackalloc int[6], V = stackalloc int[6]; int n = 0;
    for (int e = 0; e < 6; e++) {
      var a = e == 5 ? alive0 : alive[e]; var F = e == 5 ? fl0 : fl[e]; if (a == null || a.Length == F.Length) continue;
      int p = 31, r = 31, v = 31; foreach (var (f, _) in a) { p &= F[f].P; r &= F[f].Q; v &= F[f].V; }
      for (int i = 0; i < n; i++) if (((P[i] & r) | (Q[i] & p)) != 0 && BitOperations.PopCount((uint)(V[i] & v)) >= 2) return true;
      P[n] = p; V[n] = v; Q[n++] = r;
    }
    return false;
  }
  /// z 번째에 정해진 모음 칸에서 앞으로 나가 ㅃ 타 ㅃ 를 지나 다른 정해진 모음 칸에 닿았는가
  bool Dad(int z, int dep) => z >= 0 && past[z].E < 0 && past[z].Fwd && word[z + 1] == 'D' && word[z + 2] == 'A' && word[z + 3] == 'D'
    && past[z + 1].E == past[z].Cell && past[z + 2].E == past[z].Cell && past[z + 3].E == past[z].Cell && (z + 4 == dep || past[z + 4].E < 0) && word[z + 4] != word[z];
  string Loop(int dep) { var w = new string(word, 0, dep).Replace("S", ""); int n = w.Length; for (int p = 1; p < n / 3; p++) { int k = n - 1; while (k >= p && w[k] == w[k - p]) k--; if (n - k > n / 2) { int st = Math.Max(k + 1 - p, 0); return w.Substring(st, p) + " 앞 " + w[..st]; } } return "? " + w; }
  /// e: 어느 칸에서 떠난 비행 안인가 (5 는 처음, -1 은 고정 모음 칸 위). cur: 가능한 비행과 그 안의 자리
  public static long Close0;
  // 모두 두 배씩 될 때: 0 을 보기 전에 숫자 하나를 잃는가
  bool Dbl(El[] q, int read, bool reads) {
    int M = 0; foreach (var x in q) { long v = x.C; for (int i = 0; i < x.V.Length; i++) v += x.K[i] * ((x.V[i] - first) % 7 % 3 == 0 ? 53 : 49); if (v == 0) return false; M = Math.Max(M, BitOperations.TrailingZeroCount(v)); }
    if (reads && M > 3) return false;
    for (int i = first; i < read; i++) { if (!free[i] || (i - first) % 7 % 3 == 0) continue; int m = 99; foreach (var x in q) { int k = Array.IndexOf(x.V, i); if (k >= 0) m = Math.Min(m, 3 + BitOperations.TrailingZeroCount(x.K[k])); } if (m >= M) return true; }
    return false; }
  int[] Sizes() { var a = new int[6]; for (int i = 0; i < 5; i++) a[i] = alive[i]?.Length ?? 0; a[5] = alive0?.Length ?? 0; return a; }
  public static long CloseS, ClosePair, CloseB0; public static int RS, RP, RL, DS, DP, DL; public static HashSet<string> Pair = new(), Odd = new();
  // 같은 제어 상태로 돌아왔고 그동안 비행이 줄지 않았으면 앞으로의 길은 정해졌다. 그 사이의 묶음 모양을 본다
  bool Close(int dep, int c, int e, (int f, int s)[] cur, int h, int o, int nc, int nx, int bad, int shorts, int read, El[] q) {
    int[] al = null;
    for (int z = dep - 1; z >= 0; z--) { ref var p = ref past[z]; if (p.Shorts != shorts) return false; if (p.Cell != c || p.E != e || p.H != h || p.O != o) continue;
      if (e >= 0 && !p.Cur.AsSpan().SequenceEqual(cur)) continue; al ??= Sizes(); if (!p.Al.AsSpan().SequenceEqual(al)) return false;
      bool anyB = false; for (int y = z; y < dep; y++) if (word[y] == 'B') anyB = true; if (!anyB) { Close0++; return true; }
      if (p.Nx == nx && p.Nc == nc) continue; if (p.Bad != bad) return false;
      if (nc == p.Nc) { if (!Dbl(q, read, p.Reads != read)) return false; CloseS++; RS = Math.Max(RS, read - first); DS = Math.Max(DS, dep); return true; }
      if (read - first < 12) return false; ClosePair++; RP = Math.Max(RP, read - first); DP = Math.Max(DP, dep); Pair.Add(new string(word, 0, z).Replace("S", "") + "|" + new string(word, z, dep - z).Replace("S", "")); return true; }
    return false; }
  void Walk(int dep, int c, int e, (int f, int s)[] cur, El[] q, int read, int epoch, int h = 0, int o = 0, int nc = 0, int nx = 0, int bad = 0, int shorts = 0) {
    if (Check) { wh[dep + 1] = Mix(wh[dep], c); Words.Add(wh[dep + 1]); }
    Nodes++; MaxDepth = Math.Max(MaxDepth, dep); MaxRead = Math.Max(MaxRead, read - first);
    word[dep < limit ? dep : limit] = "BRADS"[c];
    if (dep >= limit) { Alive++; Left.Add(Loop(dep)); return; }
    int copies = 0; while (copies < q.Length && q[copies] == q[0]) copies++;
    if (e < 0 && Dad(dep - 4, dep)) // 두 칸이 모두 ㅃ 타 ㅃ 를 지나 서로 다른 칸으로 감
      for (int z = 0; z < dep - 4; z++) if (past[z].Cell != past[dep - 4].Cell && Dad(z, dep) && past[z + 4].Cell != c) return;
    bool alone = c == A && q.Length < 2, shortA = alone;
    for (int z = dep - 1; z >= 0 && (past[z].Read == read || past[z].Epoch == epoch); z--) {
      ref var p = ref past[z]; if (p.Short) alone = true;
      if (p.Cell != c || p.E != e) continue;
      bool stuck = p.Read == read && p.Queue.AsSpan().SequenceEqual(q);
      if (!stuck && q.Length > 0 && p.Epoch == epoch) stuck = p.Copies <= copies && !alone && (p.Queue.Length > p.Copies || q[0].V.Length > 0 || (p.Read == read && q.Length == copies));
      if (!stuck) continue;
      if (e < 0) return;
      var r = new List<(int, int)>(cur.Length); int i = 0;
      foreach (var x in cur) { while (i < p.Cur.Length && p.Cur[i].f < x.f) i++; if (i < p.Cur.Length && p.Cur[i] == x) continue; r.Add(x); }
      if (r.Count == 0) return;
      cur = r.ToArray();
    }
    if (Close(dep, c, e, cur, h, o, nc, nx, bad, shorts, read, q)) return;
    past[dep] = new(h, o, nc, nx, bad, read, shorts, Sizes(), c, e, cur, read, epoch, copies, q, shortA, true);
    if ((c == B && copies == 1) || (c == A && q.Length >= 2 && copies <= 2) || (c == R && q.Length == 0)) epoch = ++epochs;
    if (c == R) { if (q.Length == 0) { h = 1; o = 0; shorts++; } }
    else if (c == D) { if (q.Length > 0) h++; else shorts++; }
    else if (c == B) { if (q.Length > 0) { h--; if (h == 0) { nx++; if (o == 0) bad++; h = 1; o = 0; } } else shorts++; }
    else if (c == A) { if (q.Length < 2) shorts++; else if (h >= 2) { h -= 2; o++; if (h == 0) { nx++; h = 1; o = 0; } } else { nc++; if (o == 0) bad++; h = 1; o = 0; } }
    var q2 = Exec(c, q, ref read, out bool fwd, out _);
    past[dep].Fwd = fwd;
    if (q2 == null) { RL = Math.Max(RL, read - first); DL = Math.Max(DL, dep); return; } if (q2.Length == 0) return;
    if (e < 0) { e = c; cur = alive[c]; }
    var F = e == 5 ? fl0 : fl[e]; int g = fwd ? 1 : 0;
    var by = new List<(int f, int s)>[N];
    foreach (var (f, s) in cur) { int s2 = F[f].Nxt[2 * s + g]; if (s2 >= 0) (by[F[f].Cell[s2]] ??= new()).Add((f, s2)); }
    ref var al = ref (e == 5 ? ref alive0 : ref alive[e]); var keep = al;
    for (int t = 0; t < N; t++) {
      if (by[t] == null) continue; var n = by[t].ToArray();
      al = n.Length == keep.Length ? keep : n.Select(x => (x.f, 0)).ToArray();
      if (al.Length != keep.Length && Clash()) continue;
      bool fx = (mask >> t & 1) == 1;
      Walk(dep + 1, t, fx ? -1 : e, fx ? null : n, q2, read, epoch, h, o, nc, nx, bad, shorts);
    }
    al = keep;
  }
}
