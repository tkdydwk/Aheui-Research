import Round
import Frame
/-! # 실제 `다` 7자 코드
  7자 코드의 꼴(`Frame`)에서 배치(`Tile`)를 만들고, 빈 큐로 `밯` 에 온 자리를 탐색의 시작에 맞춘다. -/
namespace Aheui
variable {src : List Char} {g : List (List Char)}

theorem nm_opB {o x} (h : nmA o = some x) : x < 5 ∧ o = opB .add x := by
  unfold nmA at h; split at h <;> first | (cases h; exact ⟨by decide, rfl⟩) | cases h
theorem opB_nm : ∀ x < 5, nmA (opB .add x) = some x := by decide

/-- **7자 코드에서 온 배치** -/
theorem plus_tile (B : Shp .add src) : Nonempty (Tile (rows src)) := by
  obtain ⟨r, c, ch, d, s, b, fm, h1, h2, h3, h4, h5, h6⟩ := B.frame (N := nmA) (fun _ _ => nm_opB) opB_nm
  exact ⟨⟨r, c, ch, d, s, b, fm, h1, h2, h3, h4, h5, h6⟩⟩

/-- **`밯` 에 온 자리를 탐색의 시작에 맞춘다.** 축과 방향의 이름을 알맞게 고르면 여섯 시작 가운데 하나이다. -/
theorem Tile.start (G : Tile g) {k : Ctl} (h : nmAt g k.r k.c = some 1) (hs : k.s = 1 ∨ k.s = 2) :
    ∃ V p0 s a, a < 3 ∧ Stt (G.wd V) p0 s a ∧ ∀ n s l i, veval wrap64 g n k s l i = veval wrap64 g n (G.k V p0) s l i := by
  obtain ⟨hr, hc⟩ := G.lone _ _ _ _ 1 h (G.name 1 (by decide))
  cases hf : G.fm 1 with
  | true =>
    have hF := G.firm 1 (by decide) hf
    refine ⟨⟨(G.d 1).vert, !(G.d 1).fw⟩, ⟨1, false, false, false⟩, G.s 1 == 2, 0, by decide, ⟨?_, rfl⟩, ?_⟩
    · unfold Tile.wd; simp only [hf, if_true]
      cases (G.d 1).vert <;> cases (G.d 1).fw <;> rfl
    · refine veval_same (fun f => G.next_firm (x := 1) (by decide) hf hr hc rfl rfl f) ?_
      unfold fetch Tile.k; rw [hr, hc]
  | false =>
    refine ⟨⟨k.d.vert, !k.d.fw⟩, ⟨1, false, k.s == 2, true⟩, k.s == 2, if G.b 1 k.d.vert then 2 else 1, by split <;> decide, ?_, ?_⟩
    · have ht : (G.wd ⟨k.d.vert, !k.d.fw⟩).ty 1 = .slide (G.b 1 k.d.vert) (G.b 1 (!k.d.vert)) := by unfold Tile.wd; simp [hf]
      cases hb : G.b 1 k.d.vert with
      | true => rw [hb] at ht; exact ⟨⟨_, ht⟩, rfl⟩
      | false => rw [hb] at ht; exact ⟨⟨_, ht⟩, rfl⟩
    · intro n s l i
      have : k = G.k ⟨k.d.vert, !k.d.fw⟩ ⟨1, false, k.s == 2, true⟩ := by
        obtain ⟨r, c, d, s⟩ := k
        simp only at hr hc hs; subst hr; subst hc
        unfold Tile.k View2.x; simp only
        rcases hs with e | e <;> subst e <;> cases d <;> rfl
      rw [← this]

end Aheui
#print axioms Aheui.plus_tile
#print axioms Aheui.Tile.start
