import NoRoom
/-! # `ㅃ` 이 두 칸이면 자리를 세는 것만으로는 안 된다
  `no_room` 은 "큐에 있는 서로 다른 값의 수가 읽은 글자 수보다 끝없이 늘지 않으면(`Room`) 풀이가 없다"이다.
  여기서는 `Room` 이 성립하지 않는 8자 배치 하나를 보인다(`leak`). 풀이는 아니다. 그러니 `ㅃ` 이 두 칸인 경우에는 다른 논증이 필요하다. -/
namespace Aheui.Wall
deriving instance DecidableEq for Ctl, Pt
variable {g : List (List Char)}

/-- 명령 하나. 맨 앞의 값이 바뀌면 다음 값의 종류는 c' 이다. -/
def stp (g : List (List Char)) (x : Pt) (c' : Bool) : Option (Pt × Int) :=
  match fetch g x.k with
  | .nop | .readChr | .sel 21 => some (⟨x.b, next g x.k true, x.j, x.c⟩, 0)
  | .dup => some (⟨x.b, next g x.k true, x.j+1, x.c⟩, 0)
  | .pop => match x.j with
    | 0 => some (⟨x.b, next g x.k true, 0, c'⟩, -1)
    | j+1 => some (⟨x.b, next g x.k true, j, x.c⟩, 0)
  | .br => match x.j with
    | 0 => some (⟨x.b, next g x.k x.c, 0, c'⟩, -1)
    | j+1 => some (⟨x.b, next g x.k x.c, j, x.c⟩, 0)
  | .sub => match x.j with
    | 0 => some (⟨x.b, next g x.k true, 0, c'⟩, -1)
    | 1 => some (⟨x.b, next g x.k true, 0, c'⟩, 0)
    | j+2 => some (⟨x.b, next g x.k true, j, x.c⟩, 1)
  | _ => none
theorem stp_ok {x c' y u} (h : stp g x c' = some (y, u)) : Sl g x y u := by
  obtain ⟨b, k, j, c⟩ := x
  unfold stp at h
  split at h
  · cases h; exact .st (.inl ‹_›)
  · cases h; exact .st (.inr (.inl ‹_›))
  · cases h; exact .st (.inr (.inr ‹_›))
  · cases h; exact .du ‹_›
  · split at h <;> rename_i hj <;> simp only at hj <;> subst hj <;> cases h
    · exact .p0 ‹_›
    · exact .po ‹_›
  · split at h <;> rename_i hj <;> simp only at hj <;> subst hj <;> cases h
    · exact .b0 ‹_›
    · exact .br ‹_›
  · split at h <;> rename_i hj <;> simp only at hj <;> subst hj <;> cases h
    · exact .a0 ‹_›
    · exact .a1 ‹_›
    · exact .a2 ‹_›
  · cases h

/-- 이어진 걸음과 느는 양의 합 -/
inductive Pth (g : List (List Char)) : Pt → Pt → Int → Prop where
  | z {x} : Pth g x x 0
  | s {x y z u v} : Sl g x y u → Pth g y z v → Pth g x z (u + v)
def wlk (g : List (List Char)) : List Bool → Pt → Int → Option (Pt × Int)
  | [], x, n => some (x, n)
  | c :: cs, x, n => match stp g x c with
    | some (y, u) => wlk g cs y (n + u)
    | none => none
theorem wlk_ok : ∀ {cs x n y m}, wlk g cs x n = some (y, m) → ∃ u, Pth g x y u ∧ m = n + u
  | [], x, n, y, m, h => by cases h; exact ⟨0, .z, by omega⟩
  | c :: cs, x, n, y, m, h => by
    unfold wlk at h
    split at h
    · rename_i y' u hs
      obtain ⟨v, h1, h2⟩ := wlk_ok h
      exact ⟨u + v, .s (stp_ok hs) h1, by omega⟩
    · cases h
theorem Pth.alive {x y u} (h : Pth g x y u) (ha : Alive g y) : Alive g x := by
  induction h with
  | z => exact ha
  | s s _ ih => exact .go s (ih ha)
theorem Pth.sum {B Φ} (K : Room g B Φ) {x y u} (h : Pth g x y u) (hv : Vis g x) (ha : Alive g y) : Φ y + u ≤ Φ x := by
  induction h with
  | z => omega
  | s s h ih => have := ih (.go hv s) ha; have := K.go _ _ _ hv s (h.alive ha); omega
/-- 느는 바퀴가 있으면 `Room` 이 아니다. -/
theorem no_room_of {B Φ cs cs' x y u v} (hr : Reach g x.k) (h0 : x.j = 0) (h1 : wlk g cs x 0 = some (x, u)) (hu : 0 < u)
    (h2 : wlk g cs' x 0 = some (y, v)) (h3 : fetch g y.k = .sub ∧ y.b ≤ 1 ∧ y.j = 0) : ¬ Room g B Φ := fun K => by
  obtain ⟨u', p, e⟩ := wlk_ok h1
  obtain ⟨v', q, _⟩ := wlk_ok h2
  have hv : Vis g x := by obtain ⟨b, k, j, c⟩ := x; simp only at h0; subst h0; exact .st hr
  have ha : Alive g y := by obtain ⟨b, k, j, c⟩ := y; obtain ⟨a1, a2, a3⟩ := h3; simp only at a1 a2 a3; subst a3; exact .here a1 a2
  have := p.sum K hv (q.alive ha); omega

/-- 시작점에서 fs 대로 나가며 간 자리 -/
def rch (g : List (List Char)) : List Bool → Ctl → Option Ctl
  | [], k => some k
  | f :: fs, k => if fetch g k ≠ .halt ∧ (f = false → fetch g k ≠ .nop ∧ fetch g k ≠ .readChr ∧ fetch g k ≠ .sel 21) then rch g fs (next g k f) else none
theorem rch_ok : ∀ {fs k k'}, rch g fs k = some k' → Reach g k → Reach g k'
  | [], k, k', h, hr => by cases h; exact hr
  | f :: fs, k, k', h, hr => by
    unfold rch at h
    split at h
    · rename_i hp; exact rch_ok h (.go hr hp)
    · cases h

/-- `맣` 하나가 위에 있고, 나머지는 거의 한 줄에 있다. 글자는 `ㅎ맣밯상ㅊ타ㅃㅃ` 여덟이다. -/
def leakSrc : List Char := "뫃\n벟쳐태빼 빼생\n 허".toList
/-- **산술이 `타` 뿐이고 `ㅃ` 이 두 칸인 8자 배치 가운데 `Room` 이 성립하지 않는 것이 있다.** B 를 얼마로 잡아도 그렇다. 갈 수 있는 자리에서 값 둘을 다룰 때마다 큐가 읽은 글자보다 하나씩 더 는다. -/
theorem leak : hangulCount leakSrc = 8 ∧ (∀ k, Okq [.sub] (fetch (rows leakSrc) k)) ∧ ∀ B Φ, ¬ Room (rows leakSrc) B Φ := by
  refine ⟨by decide +kernel, fun k => ?_, fun B Φ => ?_⟩
  · have key : ∀ c ∈ leakSrc, opOf c = .nop ∨ opOf c = .halt ∨ opOf c = .printChr ∨ opOf c = .br ∨ opOf c = .readChr ∨ opOf c = .dup ∨ opOf c = .sel 21 ∨ opOf c = .sub := by decide +kernel
    left
    rcases fetch_uses leakSrc k with e | ⟨c, h1, h2⟩
    · exact .inl e
    · rw [← h2]; unfold Okay'
      rcases key c h1 with e | e | e | e | e | e | e | e <;> rw [e] <;> simp [arith]
  · refine no_room_of (x := ⟨0, ⟨1, 3, .right, 2⟩, 0, true⟩) (y := ⟨0, ⟨1, 2, .left, 2⟩, 0, true⟩) (u := 1) (v := 1)
      (cs := [true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true])
      (cs' := [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true])
      (rch_ok (fs := [false, true, true, false, true, true, true, true, true, true, true, true, false]) (k := start) (by decide +kernel) .st) rfl (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

end Aheui.Wall
#print axioms Aheui.Wall.leak
