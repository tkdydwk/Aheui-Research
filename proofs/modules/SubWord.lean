import OneWord
import Lap
/-! # 산술이 `타` 뿐이고 `ㅊ` 하나에 방향이 있는 풀이
  첫 출력 전에는 낱말 하나를 되풀이하는데(`one_word`), 그 한 바퀴에 `타` 3번과 `ㅃ` 5번이 없으면 입력을 다 읽기 전에 숫자를 잃는다(`lap_needs`). -/
namespace Aheui
variable {src : List Char}

/-- 실제 실행에서 `Sym` 을 얻는 법: 자릿수가 모두 홀수인 입력마다, 첫 출력 전에 자리 k 에 오고 큐가 s 와 D 가 말하는 대로이면 된다. -/
theorem sym_of {A} (h : Solves wrap64 src) (hok : ∀ k, Okay A (fetch (rows src) k)) {k D s} (H : Rep D s)
    (e : ∀ y, Yy y → ∃ N R t, t ≤ N ∧ Quiet (rows src) (inputText (ysOf y)) N R ∧ R t = (k, 21, Qy y s.m (D.drop s.h), inY y s.g)) : Sym (rows src) k s := by
  refine ⟨D, H, fun y hy => ?_⟩
  obtain ⟨N, R, t, h1, Q, h2⟩ := e y hy
  obtain ⟨n, T, h3, h4⟩ := solve_veval h hok _ (ys_valid hy)
  obtain ⟨m, h5⟩ := Q.left (T := T) ⟨n, by rw [Q.st]; exact h3⟩ t h1
  rw [h2] at h5; exact ⟨m, T, h5, h4⟩

/-- **`타` 는 한 바퀴에 3번, `ㅃ` 은 5번 있어야 한다.**
  풀이의 산술이 `타` 뿐이고 `ㅊ` 이 방향 모음을 가진 한 글자라고 하자. 어느 쪽 b 가 있어, 반대쪽으로 나가면 곧장 찍는다.
  b 쪽으로만 나가는 길이 자리 k 로 돌아오고 그 한 바퀴의 명령이 z 일 때(글자를 읽고 `ㅊ` 을 지난다),
  큐에 숫자가 둘 이상 든 채로 k 에 왔고 읽을 글자가 넉넉하면, z 는 `타` 3번 이상, `ㅃ` 5번 이상이다. -/
theorem sub_word (h : Solves wrap64 src) (hc : hangulCount src ≤ 100) (hok : ∀ k, Okay [.sub] (fetch (rows src) k)) (hd : OneDir (rows src)) :
    ∃ b, (∀ k, fetch (rows src) k = .br → Hits (rows src) (fun k => fetch (rows src) k = .printChr) (next (rows src) k !b)) ∧
    ∀ k s n M z, Sym (rows src) k s → k.s ≤ 2 → itb (rows src) b n k = k → wd (rows src) b k n = z → 1 ≤ z.count .rd → 1 ≤ z.count .br →
      s.l.length - s.h + s.m + (z.count .sub + z.count .rd) * (s.l.length - s.h + s.m + 2) + 2 ≤ M →
      s.g + z.count .rd * M + hangulCount src * (4 * 3) ≤ 354 →
      3 ≤ z.count .sub ∧ 5 ≤ z.count .dup := by
  have hok' : ∀ k, Okay arith (fetch (rows src) k) := fun k => by
    rcases hok k with e | e | e | e | e | e | e | e | ⟨_, e⟩ <;> unfold Okay <;> simp [e]
  obtain ⟨b, hE⟩ := one_exit h hc hok' hd
  refine ⟨b, hE, fun k s n M z S hs hret hz hr hb hM hg => ?_⟩
  have := lap_needs hok hE S hs hret hz hr hM hg
  omega

end Aheui

/-! ### 예: 한계는 정확하다
  `타타ㅃㅃ타밯ㅃㅃㅃㅊ` 는 (3, 5, 1) 이고 실제로 숫자를 지킨다. `ㅃ` 이 하나 모자라면 곧 잃는다. -/
namespace Keep
def laps (κ : Nat → Bool) (z : List Cm) : Nat → St → Option St
  | 0, s => some s
  | n+1, s => match run κ z s with | none => none | some s' => laps κ z n s'
example : ((laps Aheui.kd [.dup, .dup, .sub, .rd, .dup, .dup, .dup, .br, .sub, .sub] 60 ⟨0, 1, 5, [false, true, true]⟩).isSome) = true := by decide +kernel
example : ((laps Aheui.kd [.dup, .dup, .sub, .rd, .dup, .dup, .br, .sub, .sub] 7 ⟨0, 1, 5, [false, true, true]⟩).isSome) = false := by decide +kernel
end Keep
#print axioms Aheui.sub_word
