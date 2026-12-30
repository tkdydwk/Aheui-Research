import Choose
/-! # `타` 를 쓰는 7자 풀이는 없다
  고른 입력들로 `Fam` 을 만들어 `empty_false` 에 넣는다. 탐색의 결론 `Walked` 는 여기서 가정이고, `Walks.lean` 의 `walks_fin` 이 그것이다. -/
namespace Aheui
variable {src : List Char} {p : List Char} {neg : Bool} {A C : List Int} {r0 : Nat}

/-- `상` 을 만나기 전에 o 를 찍었을 때, 그 뒤의 입력들 -/
def Jt.fam (J : Jt Rt 6 p (cr r0) neg A C) (h2 : r0 ≤ 2) (o : List Char) (ho : o.length ≤ 1) : Fam r0 where
  small := by omega
  lo := low
  hlo := low_or
  e := if o = [] then 45 else 49
  odd := by split <;> decide
  I := Ip (text (C ++ [-1000]))
  Good := fun x T => Accept (nms A C neg (nl6 x)) (o ++ T)
  read := fun x hx i _ hi => ⟨_, ip_step _ _ hi, cc_val hx i⟩
  tail := fun x x' _ _ i _ _ h => ip_tail _ h
  first := fun x T hx h => by
    obtain ⟨r, e⟩ := J.head rsv_rt (gd_nl hx neg) h
    rcases o with _ | ⟨c, _ | ⟨c', o⟩⟩
    · have e : T = '-' :: '1' :: r := e
      exact ⟨_, _, e, fun v hv => by rw [if_pos rfl]; exact chr_eq (by decide) hv⟩
    · have e : T = '1' :: r := (List.cons.inj e).2
      exact ⟨_, _, e, fun v hv => by rw [if_neg (by simp)]; exact chr_eq (by decide) hv⟩
    · simp at ho
  det := fun x x' T hx hx' h h' i hi h1 h3 => by
    unfold Free at hi
    obtain ⟨m, hm, e⟩ : ∃ m < 6, i = 4 * m + 2 ∨ i = 4 * m + 3 ∨ i = 4 * m + 4 := ⟨(i - 2) / 4, by omega, by omega⟩
    obtain ⟨m', hm', e'⟩ := mem_sgn.1 (J.same rsv_rt (gd_nl hx neg) (gd_nl hx' neg) h h' _ (mem_sgn.2 ⟨m, hm, rfl⟩))
    have := (sg_inj hx hx' hm hm' e').2
    rcases e with rfl | rfl | rfl; exact this.1; exact this.2.1; exact this.2.2

/-- **`타` 를 쓰는 7자 풀이는 없다.** 탐색의 결론 `Walked` 를 가정한다. 걸음 제한은 없다. -/
theorem no_sub_of (hW : Walked) (h : Solves wrap64 src) (h7 : hangulCount src ≤ 7) : ¬ Uses src .sub := by
  classical
  intro hs
  have B := shp_of h h7 (.inr rfl) hs
  obtain ⟨k, p, o, c, neg, A, C, hr, J, h3, _⟩ := B.begin rsv_rt (K := 6) (by decide) h
  -- 처음의 정해진 글자는 짝수만 쓴다: 아무것도 읽지 않았으면 `8⏎` 로 시작한다
  obtain ⟨r0, A, C, neg, h2, J⟩ : ∃ r0 A C neg, r0 ≤ 2 ∧ Jt Rt 6 p (cr r0) neg A C := by
    rcases h3 with rfl | rfl | ⟨_, rfl⟩
    · exact ⟨2, A, C, neg, by decide, J⟩
    · exact ⟨1, A, C, neg, by decide, J⟩
    · exact ⟨0, [], _, false, by decide, feed_nil rsv_rt (by decide) (.inl rfl)⟩
  let F := J.fam h2 o hr.o1
  have run : ∀ x, ∃ n, On low x → ∃ T, veval wrap64 (rows src) n k 21 [] (F.I x r0) = some T ∧ F.Good x T := fun x => by
    by_cases hx : On low x
    · obtain ⟨n, T, e⟩ := hr.run _ (J.valid rsv_rt (gd_nl hx neg)) (Ip (text (C ++ [-1000])) x r0)
        (by rw [← ip_cr hx _ h2]; exact J.eq _ _ (by have := num_range hx 0; omega) rfl)
      exact ⟨n, fun _ => ⟨T, e⟩⟩
    · exact ⟨0, fun h => absurd h hx⟩
  obtain ⟨N, hN⟩ := Classical.axiomOfChoice run
  refine empty_false hW B (2 - r0) r0 F N k (by omega) hr.s fun x hx => ?_
  obtain ⟨T, f1, f2⟩ := hN x hx
  exact ⟨N x, T, Nat.le_refl _, f1, f2⟩

/-- **7자 이하의 풀이는 `다` 를 쓰는 코드뿐이다.** -/
theorem seven_add_only (hW : Walked) (h : Solves wrap64 src) (h7 : hangulCount src ≤ 7) : Uses src .add := by
  obtain ⟨o, ho, h1, _⟩ := seven_only h h7
  rcases ho with e | e
  · subst e; exact h1 _ (by simp)
  · subst e; exact absurd (h1 _ (by simp)) (no_sub_of hW h h7)

end Aheui
#print axioms Aheui.no_sub_of
#print axioms Aheui.seven_add_only
