// `타` 만 쓰는 7자 코드: 입력 글자를 하나도 잃지 않고 큐를 돌릴 수 있는가? 설명은 README.md.
// 칸: ㅊ 밯 타 ㅃ 상. ㅎ 에 닿거나 큐에 값이 있을 때 맣 에 닿으면 틀리고, 큐가 비면 다른 시작으로 넘긴다. 그래서 두 칸은 따로 두지 않는다.
using System.Numerics;
using System.Text;

if (args.Length < 2) { Console.WriteLine("lossless <첫 줄> <읽은 글자 수> [점검할 초] [걸음 한도]"); return; }
Console.OutputEncoding = Encoding.UTF8;
int check = args.Length > 2 ? int.Parse(args[2]) : 0, limit = args.Length > 3 ? int.Parse(args[3]) : 400, read = int.Parse(args[1]);
var lines = Lines.Build(); Flights.Init(lines); Search.Check = check > 0;
long nodes = 0, alive = 0;
for (int m = 0; m < 32; m++) {
  var s = new Search(args[0], read, limit); s.Run(m); nodes += s.Nodes; alive += s.Alive;
  Console.WriteLine($"정해진 모음 {string.Concat("ㅊ밯타ㅃ상".Where((_, i) => (m >> i & 1) == 1)).PadRight(5, '-')} 갈래 {s.Nodes,9:N0} 살아남음 {s.Alive} 걸음 {s.MaxDepth} 읽음 {s.MaxRead} 상수 {s.MaxConst} 피할 숫자 {s.MaxAvoid}");
}
Console.WriteLine($"합계 갈래 {nodes:N0} 살아남음 {alive}");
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

readonly record struct El(int Id, int Sign, long C);

class Search {
  const int B = 0, R = 1, A = 2, D = 3, S = 4, N = 5;
  public long Nodes, Alive; public int MaxRead, MaxDepth, MaxAvoid; public long MaxConst;
  readonly string input; readonly bool[] free; readonly int first, limit; int epochs, mask;
  readonly HashSet<(int id, long digit)> avoid = new();
  readonly Fl[][] fl = new Fl[N][]; readonly (int f, int s)[][] alive = new (int, int)[N][]; // 떠나는 칸마다 아직 가능한 비행
  Fl[] fl0; (int f, int s)[] alive0;
  record struct Past(int Cell, int E, (int f, int s)[] Cur, int Read, int Epoch, int Copies, El[] Queue, bool Short, bool Fwd);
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
        if (q.Length > 0 && p.ep == ep && p.copies <= copies && !alone && (p.len > p.copies || q[0].Id >= 0 || (p.read == read && q.Length == copies))) goto end;
      }
      if (cell != S || sf) { Seen++; if (!Words.Contains(w)) { Miss++; break; } }
      hist.Add((st, read, copies, q.Length, sh, q, ep));
      if ((cell == B && copies == 1) || (cell == A && q.Length >= 2 && copies <= 2) || (cell == R && q.Length == 0)) ep++;
      var q2 = Exec(cell, q, ref read, out bool fwd, out _);
      if (q2 == null || q2.Length == 0 || Blocked(q2) || Three(q2)) break;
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
      case R: { var e = free[read] ? new El(read, 1, 0) : new El(-1, 0, input[read]); read++; return [.. q, e]; }
      case D: if (q.Length == 0) { fwd = false; return q; } return [q[0], .. q];
      case B: {
        if (q.Length == 0) { fwd = false; return q; }
        var x = q[0]; var rest = q[1..];
        if (x.Id < 0) { fwd = x.C != 0; return rest; }
        if (rest.Length == 0 || rest[0].Id != x.Id) return null;            // 마지막 사본을 버림
        long digit = -x.Sign * x.C - 48;                                    // 값이 0 이 되는 숫자는 입력에서 피한다
        if (digit is >= 0 and <= 9 && avoid.Add((x.Id, digit))) MaxAvoid = Math.Max(MaxAvoid, avoid.Count(z => z.id == x.Id));
        return rest;
      }
      default: {
        if (q.Length < 2) { fwd = false; return q; }
        var a = q[0]; var b = q[1]; var rest = q[2..]; MaxConst = Math.Max(MaxConst, Math.Abs(b.C - a.C));
        if (a.Id >= 0 && b.Id >= 0) {
          if (a.Id != b.Id || rest.Length == 0 || rest[0].Id != a.Id) return null; // 다른 두 글자의 차, 또는 마지막 두 사본의 차
          return [.. rest, new El(-1, 0, 0)];
        }
        if (a.Id >= 0) { moved = true; return [.. rest, new El(a.Id, -a.Sign, b.C - a.C)]; }
        if (b.Id >= 0) { moved = true; return [.. rest, new El(b.Id, b.Sign, b.C - a.C)]; }
        return [.. rest, new El(-1, 0, b.C - a.C)];
      }
    }
  }

  /// (Lean: blocked) 맨 앞이 자유 글자이고 바로 뒤가 다른 자유 글자
  static bool Blocked(El[] q) {
    if (q[0].Id < 0) return false;
    int i = 0; while (i < q.Length && q[i] == q[0]) i++;
    return i < q.Length && q[i].Id >= 0;
  }
  /// (Lean: blocked3) 큐의 끝에 자유 글자 셋이 붙음
  static bool Three(El[] q) => q.Length >= 3 && q[^1].Id >= 0 && q[^2].Id >= 0 && q[^3].Id >= 0 && q[^1].Id != q[^2].Id && q[^2].Id != q[^3].Id;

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
  /// e: 어느 칸에서 떠난 비행 안인가 (5 는 처음, -1 은 고정 모음 칸 위). cur: 가능한 비행과 그 안의 자리
  void Walk(int dep, int c, int e, (int f, int s)[] cur, El[] q, int read, int epoch) {
    if (Check) { wh[dep + 1] = Mix(wh[dep], c); Words.Add(wh[dep + 1]); }
    Nodes++; MaxDepth = Math.Max(MaxDepth, dep); MaxRead = Math.Max(MaxRead, read - first);
    word[dep < limit ? dep : limit] = "BRADS"[c];
    if (dep >= limit) { Alive++; return; }
    int copies = 0; while (copies < q.Length && q[copies] == q[0]) copies++;
    if (e < 0 && Dad(dep - 4, dep)) // 두 칸이 모두 ㅃ 타 ㅃ 를 지나 서로 다른 칸으로 감
      for (int z = 0; z < dep - 4; z++) if (past[z].Cell != past[dep - 4].Cell && Dad(z, dep) && past[z + 4].Cell != c) return;
    bool alone = c == A && q.Length < 2, shortA = alone;
    for (int z = dep - 1; z >= 0 && (past[z].Read == read || past[z].Epoch == epoch); z--) {
      ref var p = ref past[z]; if (p.Short) alone = true;
      if (p.Cell != c || p.E != e) continue;
      bool stuck = p.Read == read && p.Queue.AsSpan().SequenceEqual(q);
      if (!stuck && q.Length > 0 && p.Epoch == epoch) stuck = p.Copies <= copies && !alone && (p.Queue.Length > p.Copies || q[0].Id >= 0 || (p.Read == read && q.Length == copies));
      if (!stuck) continue;
      if (e < 0) return;
      var r = new List<(int, int)>(cur.Length); int i = 0;
      foreach (var x in cur) { while (i < p.Cur.Length && p.Cur[i].f < x.f) i++; if (i < p.Cur.Length && p.Cur[i] == x) continue; r.Add(x); }
      if (r.Count == 0) return;
      cur = r.ToArray();
    }
    past[dep] = new(c, e, cur, read, epoch, copies, q, shortA, true);
    if ((c == B && copies == 1) || (c == A && q.Length >= 2 && copies <= 2) || (c == R && q.Length == 0)) epoch = ++epochs;
    var q2 = Exec(c, q, ref read, out bool fwd, out _);
    past[dep].Fwd = fwd;
    if (q2 == null || q2.Length == 0 || Blocked(q2) || Three(q2)) return;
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
      Walk(dep + 1, t, fx ? -1 : e, fx ? null : n, q2, read, epoch);
    }
    al = keep;
  }
}
