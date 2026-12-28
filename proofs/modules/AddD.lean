import Early
/-! # `다` 만 쓰는 코드 (4): 읽는 동안 넘침이 없는 풀이에는 큐에서 자라는 순환이 있다

`상` 을 늦게 만나는 입력의 수는 `Early` 에서 세었다. 일찍 만나는 입력은 큐가 자라지 않으면 끝까지 짧은 상태로 남으므로 역시 몇 가지 안 된다. -/
namespace Aheui
variable {src : List Char}

def nQ : Nat := 2 * (2 * (168 * (2 * (2^63)^18)))

set_option exponentiation.threshold 2000 in
theorem numAdd : nQ + (nS + (nX * 6^219 + 6^225 * nK nW)) < 6^444 := by decide +kernel

/-- 읽는 동안 넘침이 없는 7자 이하 풀이는, 어떤 입력에서 입력이 남아 있을 때 큐에서 자라는 순환에 들어선다. -/
theorem need_loop (h : Solves wrap64 src) (hc : hangulCount src ≤ 7) (hok : ∀ k, AddOp (fetch (rows src) k))
    (hU : Card (Up (rows src)) 16) (hq : NoOv src) :
    ∃ x k l i, Rch (rows src) (inputText (ba x ++ [1000])) k 21 l i ∧ i ≠ [] ∧ GAt (rows src) k l := by
  classical
  apply Classical.byContradiction
  intro hno
  have tot : ∀ a, a < 6^444 ∧ Early src a → ∃ c, RC src a c := by
    intro a ⟨hlt, he⟩
    obtain ⟨n, T, e, ha⟩ := solve_veval h hok _ (valid_ba a 1000 (.inl rfl))
    obtain ⟨n2, T2, e2, ha2⟩ := solve_veval h hok _ (valid_ba a (-1000) (.inr rfl))
    obtain ⟨v, hv, ⟨t1, ht1⟩, t2, ht2⟩ := two_runs ha ha2
    have hq' := hq _ (valid_ba a 1000 (.inl rfl))
    have hp := input_pos (ba a ++ [1000])
    have es := inp_split hlt
    have hne : T ≠ T2 := by intro h0; rw [ht1, ht2] at h0; simp at h0
    have hap : Apart T T2 := by
      intro o A B h1 h2
      rcases o with _ | ⟨x1, _ | ⟨x2, o⟩⟩
      · simp
      · simp
      · exfalso
        rw [ht1] at h1; rw [ht2] at h2
        simp at h1 h2
        rw [← h1.2.1] at h2; exact absurd h2.2.1 (by decide)
    have hI : inputText (ba a ++ [1000]) = (hd9 ++ text (bl 444 0 a)) ++ (yy ++ fin1) := by rw [inp1, es]
    have hno' : ∀ k l i, Rch (rows src) ((hd9 ++ text (bl 444 0 a)) ++ (yy ++ fin1)) k 21 l i → i ≠ [] → ¬ GAt (rows src) k l :=
      fun k l i h1 h2 h3 => hno ⟨a, k, l, i, hI ▸ h1, h2, h3⟩
    rw [inp1, es] at e hq' hp
    rw [inp2, es] at e2
    obtain ⟨o0, k', x', hx1, hx2, _, g6, g7, g8, d3⟩ := he
    obtain ⟨m, T1, g3, g1⟩ := d3 _ _ _ e
    obtain ⟨m2, T3, g4, g2⟩ := d3 _ _ _ e2
    have g5 := QA.reach g8 (hq _ (valid_ba a 1000 (.inl rfl)))
    rw [hI] at g8
    have hp' : ∀ c ∈ x' ++ (yy ++ fin1), P1 (c.toNat : Int) := by
      intro c hc1; apply hp c
      rcases List.mem_append.1 hc1 with h | h
      · exact List.mem_append_left _ (hx2.subset h)
      · exact List.mem_append_right _ h
    rcases pass hok hU hno' yy fin1 fin2 (by simp [fin1]) (by rw [yy_len]; exact Nat.le_refl _) m k' 21 [] x' o0 T1 m2 T3 g8 hx1 rfl
      (win_new (by simp) g6 g7) (by simp) hp' g5 g6 g7 g3 g4 (by rw [← g1, ← g2]; exact hap) with ⟨o, k, s, l, m, T', h1, ho1, h2, h3, h4, h5, h6⟩ | h1
    · rw [← g1] at h1
      have ho : ∃ b, o = ob b := by
        rcases o with _ | ⟨x1, _ | ⟨x2, o⟩⟩
        · exact ⟨true, rfl⟩
        · refine ⟨false, ?_⟩
          rw [h1] at ht1; simp at ht1; rw [ht1.1]; rfl
        · simp at ho1
      obtain ⟨b, hb⟩ := ho
      have hs : ∃ b, s = sb b := by rcases h4 with h | h <;> subst h; exact ⟨true, rfl⟩; exact ⟨false, rfl⟩
      obtain ⟨b', hb'⟩ := hs
      subst hb; subst hb'
      exact ⟨(v, b, k, b', l), ⟨trivial, trivial, h3, trivial, h5, h6⟩, m, T', h2, by rw [← hv, h1]⟩
    · exact absurd (by rw [g1, g2, h1]) hne
  have c1 : Card (fun a => a < 6^444 ∧ Early src a) nQ :=
    (card_vc hc).rel (R := RC src) (fun x hx => by obtain ⟨c, h⟩ := tot x hx; exact ⟨c, h.1, h⟩) (fun x y c hx hy h h' => rc_inj hx.1 hy.1 h h')
  have cd : Card (fun x : Nat => x < 6^444) (nQ + (nS + (nX * NB + NA * nK nW))) :=
    Card.union (A := Early src) (B := fun a => ¬ Early src a) c1 (late_card h (Nat.le_trans hc (by decide)) hok) (fun a _ => Classical.em _)
  have := cd.len (List.range (6^444)) List.nodup_range (fun a ha => List.mem_range.1 ha)
  rw [List.length_range] at this
  exact absurd numAdd (Nat.not_lt.2 this)

end Aheui
