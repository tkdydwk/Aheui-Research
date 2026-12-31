import NoTa
import Echo
/-! # 산술이 `타` 뿐이고 `ㅊ` 이 한 칸이면 풀이가 없다
  `ㅊ` 의 모음에 방향이 있으면 그대로 되고(`no_ta`), 방향이 없으면 `ㅊ` 에 한 칸 걸음으로만 들어갈 때 된다(`no_one`).
  걸음을 두 칸으로 바꾸는 모음(ㅑㅕㅛㅠ)이 하나도 없으면 늘 그렇다(`no_one_short`). -/
namespace Aheui
open Echo

/-- `ㅊ` 이 한 칸이고 모음에 방향이 있으면, `맣` 에 닿을 수 있는 한 어느 쪽이든 하나는 곧장 `맣` 에 닿는다. -/
theorem Echo.rank_firm {g} (h1 : One g) {ch d s} (hc : ∀ k, fetch g k = .br → cellAt g k.r k.c = some ch) (hF : Firm ch d s) : Rank1 g (open Classical in fun k => if Str g k then 0 else 1) where
  le k := by split <;> omega
  fw k _ hb hp h0 _ := by
    by_cases h : Str g k
    · have : Str g (next g k true) := by cases h with
        | pr h => exact absurd h hp
        | more _ _ h => exact h
      simp only [if_pos this]; omega
    · simp only [if_neg h]; split <;> omega
  br k _ hb hcan := by
    have hk : ¬ Str g k := (Fly.here hb).str
    refine ⟨fun f _ => by simp only [if_neg hk]; split <;> omega, ?_⟩
    by_cases h : ∃ f, Str g (next g k f)
    · obtain ⟨f, h⟩ := h
      exact ⟨f, fun _ => by simp only [if_neg hk, if_pos h]; omega⟩
    · refine absurd hcan (shut (T := fun x => fetch g x = .br) (fun x hx f => ⟨fun h' => h ⟨f, ?_⟩, fun b h => h.br⟩) hb hb)
      obtain ⟨er, ec⟩ := h1 k x hb hx
      rw [next_leave (hc k hb), hF.2, er, ec]; rwa [next_leave (hc x hx), hF.2] at h'

variable {src : List Char}

/-- **산술이 `타` 뿐이고, `ㅊ` 이 한 칸이며 늘 한 칸 걸음으로 들어가면 풀이가 없다.** 모음과 글자 수(2^20 자까지)에 조건이 없다. -/
theorem no_one (h : Solves wrap64 src) (hc : hangulCount src ≤ 2^20) (hok : ∀ k, Okay' [.sub] (fetch (rows src) k)) (h1 : One (rows src)) (hw : Slow (rows src)) : False := by
  by_cases hF : ∃ k ch d s, fetch (rows src) k = .br ∧ cellAt (rows src) k.r k.c = some ch ∧ Firm ch d s
  · obtain ⟨k, ch, d, s, a, b, c⟩ := hF
    exact no_rank1 h hc hok (rank_firm h1 (fun k' hk' => by obtain ⟨er, ec⟩ := h1 k' k hk' a; rw [er, ec]; exact b) c)
  · refine no_rank1 h hc hok (rank_slide h1 hw fun k ch hk e => ?_)
    rcases vowel ch with ⟨d, s, h⟩ | h
    · exact (hF ⟨k, ch, d, s, hk, e, h⟩).elim
    · exact h

/-- 걸음을 두 칸으로 바꾸는 모음(ㅑㅕㅛㅠ)이 없다. -/
def Short (g : List (List Char)) : Prop := ∀ r c ch d, cellAt g r c = some ch → (turn ch d 1).2 = 1
theorem Short.slow {g} (h : Short g) : Slow g := fun k hr hb => by
  clear hb
  induction hr with
  | st => rfl
  | @go k f _ _ ih =>
    unfold next
    cases e : cellAt g k.r k.c with
    | none => exact ih
    | some ch => have := h _ _ _ k.d e; rw [← ih] at this; exact this.trans ih
/-- 산술이 `타` 뿐이고 `ㅊ` 이 한 칸이고 ㅑㅕㅛㅠ 가 없으면 풀이가 없다. -/
theorem no_one_short (h : Solves wrap64 src) (hc : hangulCount src ≤ 2^20) (hok : ∀ k, Okay' [.sub] (fetch (rows src) k)) (h1 : One (rows src)) (hs : Short (rows src)) : False :=
  no_one h hc hok h1 hs.slow

/-- 산술이 `타` 뿐이고, `ㅊ` 이 방향 모음을 가진 한 글자이면 풀이가 없다. 걸음에도 조건이 없다. -/
theorem no_ta (h : Solves wrap64 src) (hc : hangulCount src ≤ 2^20) (hok : ∀ k, Okay' [.sub] (fetch (rows src) k)) (hd : OneDir (rows src)) : False := by
  obtain ⟨r, c, hd⟩ := hd
  have key : ∀ k, fetch (rows src) k = .br → ∃ ch, cellAt (rows src) k.r k.c = some ch ∧ k.r = r ∧ k.c = c ∧ isHangul ch = true ∧ dirV ((ch.toNat - 0xAC00) / 28 % 21) = true := fun k hk => by
    obtain ⟨ch, a, b⟩ := hg_of hk (by decide)
    have : opOf ch = .br := by unfold fetch at hk; rw [a] at hk; exact hk
    obtain ⟨h1, h2, h3⟩ := hd _ _ ch a this
    exact ⟨ch, a, h1, h2, b, h3⟩
  have h1 : One (rows src) := fun k k' hk hk' => by
    obtain ⟨_, _, a, b, _⟩ := key k hk; obtain ⟨_, _, a', b', _⟩ := key k' hk'
    exact ⟨a.trans a'.symm, b.trans b'.symm⟩
  by_cases hB : ∃ k, fetch (rows src) k = .br
  · obtain ⟨k, hk⟩ := hB
    obtain ⟨ch, a, b, c', hh, dv⟩ := key k hk
    have tv : ∀ d s, turn ch d s = turnV ((ch.toNat - 0xAC00) / 28 % 21) d s := fun d s => if_pos hh
    rcases vowel ch with ⟨d, s, hF⟩ | ⟨t, hS⟩
    · exact no_rank1 h hc hok (rank_firm h1 (fun k' hk' => by obtain ⟨er, ec⟩ := h1 k' k hk' hk; rw [er, ec]; exact a) hF)
    · have e := turnV_dir dv .right .up 1 1
      rw [← tv, ← tv, hS, hS] at e
      revert e; generalize t (Dir.vert .right) = x; generalize t (Dir.vert .up) = y
      cases x <;> cases y <;> decide
  · exact no_one h hc hok h1 fun k _ hk => (hB ⟨k, hk⟩).elim

end Aheui
#print axioms Aheui.no_one
#print axioms Aheui.no_one_short
#print axioms Aheui.no_ta
