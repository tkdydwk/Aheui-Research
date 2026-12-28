import Real
/-! # 큐의 실제 값
  실제 큐의 원소는 상수이거나 ±x + c 이다. x 는 읽은 자유 숫자의 문자 코드(홀수)이고 c 는 짝수라서, x 가 무엇이든 0 이 아니다.
  명령 하나를 마치면 실제 큐는 `World` 의 큐와 다시 맞는다(`dstep`). 자유 숫자의 값에는 조건이 홀수라는 것밖에 없다. -/
namespace Aheui

inductive Dat where
  | con (c : Int)
  | fr (i : Nat) (p c : Int)

def Dat.elt : Dat → Elt | .con c => .con c | .fr i _ _ => .fr i
/-- 자유 숫자의 값이 x 일 때의 실제 값 -/
def Dat.val (x : Nat → Int) : Dat → Int | .con c => c | .fr i p c => wrap64 (p * x i + c)
def Dat.id : Dat → Option Nat | .con _ => none | .fr i _ _ => some i
def Dat.Fine : Dat → Prop | .con c => c % 2 = 0 | .fr _ p c => (p = 1 ∨ p = -1) ∧ c % 2 = 0
/-- 큐에 있는 자유 숫자의 번호 -/
def ids (D : List Dat) : List Nat := D.filterMap Dat.id
/-- 맨 앞의 사본들 말고는 같은 자유 숫자가 두 번 나오지 않는다 -/
def Dis (D : List Dat) : Prop := ∃ n a r, D = List.replicate n a ++ a :: r ∧ (ids (a :: r)).Nodup

def Free (i : Nat) : Prop := i ≠ 0 ∧ i % 4 ≠ 1
/-- i 번째로 읽는 글자 -/
def rdD (i : Nat) : Dat := if i = 0 then .con 56 else if i % 4 = 1 then .con 10 else .fr i 1 0
theorem rdD_elt (i) : (rdD i).elt = inp0 i := by unfold rdD inp0; split <;> (try split) <;> rfl
theorem rdD_fine (i) : (rdD i).Fine := by unfold rdD; split <;> (try split) <;> simp [Dat.Fine]
theorem rdD_free {i j} : (rdD i).id = some j ↔ Free i ∧ j = i := by
  unfold rdD Free; split <;> (try split) <;> simp [Dat.id, *] <;> exact ⟨fun h => h.symm, fun h => h.symm⟩

theorem ids_con (c t) : ids (.con c :: t) = ids t := rfl
theorem ids_fr (i p c t) : ids (.fr i p c :: t) = i :: ids t := rfl
theorem ids_app (a b) : ids (a ++ b) = ids a ++ ids b := List.filterMap_append
theorem mem_ids {D i} : i ∈ ids D ↔ ∃ d ∈ D, d.id = some i := List.mem_filterMap
theorem ids_one {d : Dat} {i} : i ∈ ids [d] ↔ d.id = some i := by rw [mem_ids]; simp
theorem ids_tail {a D i} (h : i ∈ ids D) : i ∈ ids (a :: D) := by
  obtain ⟨d, h1, h2⟩ := mem_ids.1 h; exact mem_ids.2 ⟨d, List.mem_cons_of_mem _ h1, h2⟩
theorem nodup_tail {a D} (h : (ids (a :: D)).Nodup) : (ids D).Nodup := by
  cases a with | con c => exact h | fr i p c => exact (List.nodup_cons.1 h).2

theorem dis_of {D} (h0 : D ≠ []) (h : (ids D).Nodup) : Dis D := by
  cases D with | nil => exact absurd rfl h0 | cons a r => exact ⟨0, a, r, rfl, h⟩
theorem dis_tail {a t} (h : Dis (a :: t)) (h0 : t ≠ []) : Dis t := by
  obtain ⟨n, b, r, e, h⟩ := h
  cases n with
  | zero => cases e; exact dis_of h0 (nodup_tail h)
  | succ n => cases e; exact ⟨n, _, r, rfl, h⟩
/-- 맨 앞의 사본이 바로 뒤에 있거나, 겹치는 번호가 없다 -/
theorem dis_front {a t} (h : Dis (a :: t)) : (∃ t', t = a :: t') ∨ (ids (a :: t)).Nodup := by
  obtain ⟨n, b, r, e, h⟩ := h
  cases n with
  | zero => cases e; exact .inr h
  | succ n =>
    cases e
    left
    cases n with
    | zero => exact ⟨r, rfl⟩
    | succ n => exact ⟨_, rfl⟩
theorem nodup_snoc {D d} (h : (ids D).Nodup) (hd : ∀ i, d.id = some i → i ∉ ids D) : (ids (D ++ [d])).Nodup := by
  rw [ids_app, List.nodup_append]
  refine ⟨h, ?_, fun a ha b hb e => hd b (ids_one.1 hb) (e ▸ ha)⟩
  cases d with | con c => exact List.nodup_nil | fr i p c => exact List.nodup_cons.2 ⟨List.not_mem_nil, List.nodup_nil⟩
theorem dis_snoc {D d} (h : Dis D) (hd : ∀ i, d.id = some i → i ∉ ids D) : Dis (D ++ [d]) := by
  obtain ⟨n, a, r, rfl, h⟩ := h
  refine ⟨n, a, r ++ [d], by simp, nodup_snoc (D := a :: r) h fun i hi hm => hd i hi ?_⟩
  rw [ids_app]; exact List.mem_append_right _ hm

def opc : Nat → Op | 0 => .br | 1 => .readChr | 2 => .sub | 3 => .dup | _ => .sel 21

theorem fr_ne {p c x : Int} (hx : x % 2 = 1) (h : (p = 1 ∨ p = -1) ∧ c % 2 = 0) : wrap64 (p * x + c) ≠ 0 := by
  unfold wrap64; rcases h with ⟨rfl | rfl, h⟩ <;> omega
theorem fr_odd {p c x : Int} (hx : x % 2 = 1) (h : (p = 1 ∨ p = -1) ∧ c % 2 = 0) : wrap64 (p * x + c) % 2 = 1 := by
  unfold wrap64; rcases h with ⟨rfl | rfl, h⟩ <;> omega
theorem wrap_l (a b : Int) : wrap64 (b - wrap64 a) = wrap64 (b - a) := by unfold wrap64; omega
theorem wrap_r (a b : Int) : wrap64 (wrap64 b - a) = wrap64 (b - a) := by unfold wrap64; omega

/-- 명령 하나의 결과: 실제 큐 D 가 D' 이 되고, 입력은 `밯` 일 때만 한 글자 준다 -/
structure DStep (c rd : Nat) (D D' : List Dat) (q' : List Elt) (f : Bool) : Prop where
  elt : D'.map Dat.elt = q'
  ne : D' ≠ []
  fine : ∀ d ∈ D', d.Fine
  dis : Dis D'
  ids : ∀ i, i ∈ Aheui.ids D' ↔ i ∈ Aheui.ids D ∨ (c = 1 ∧ Free rd ∧ i = rd)
  run : ∀ x : Nat → Int, (∀ i, x i % 2 = 1) → ∀ J J', (if c = 1 then ∃ ch : Char, J = ch :: J' ∧ (ch.toNat : Int) = (rdD rd).val x else J' = J) →
    vexec wrap64 (opc c) 21 (D.map (Dat.val x)) J = .ok f [] 21 (D'.map (Dat.val x)) J'

variable {D : List Dat} {rd : Nat} {q' : List Elt} {rd' : Nat} {f : Bool}

theorem dstep0 (hF : ∀ d ∈ D, d.Fine) (hS : D ≠ [] → Dis D) (h : aop inp0 0 (D.map Dat.elt) rd = some (q', rd', f)) : rd' = rd ∧ ∃ D', DStep 0 rd D D' q' f := by
  cases D with
  | nil => cases h
  | cons a t =>
    have hS := hS (by simp)
    cases a with
    | con c =>
      have h : (if t.map Dat.elt = [] then none else some (t.map Dat.elt, rd, decide (c ≠ 0))) = some (q', rd', f) := h
      split at h
      · cases h
      · rename_i ht
        cases h
        have ht : t ≠ [] := fun e => ht (by rw [e]; rfl)
        refine ⟨rfl, t, rfl, ht, fun d hd => hF d (List.mem_cons_of_mem _ hd), dis_tail hS ht, fun i => by simp [ids_con], fun x _ J J' hJ => ?_⟩
        rw [if_neg (by decide)] at hJ; subst hJ; rfl
    | fr i p c =>
      have h : (if (t.map Dat.elt).head? = some (.fr i) then some (t.map Dat.elt, rd, true) else none) = some (q', rd', f) := h
      split at h
      · rename_i ht
        cases h
        obtain ⟨t', rfl⟩ : ∃ t', t = .fr i p c :: t' := by
          rcases dis_front hS with h | h
          · exact h
          · exfalso
            cases t with
            | nil => cases ht
            | cons b t =>
              cases b with
              | con _ => cases ht
              | fr j _ _ => cases ht; exact (List.nodup_cons.1 h).1 (List.mem_cons_self ..)
        refine ⟨rfl, _, rfl, by simp, fun d hd => hF d (List.mem_cons_of_mem _ hd), dis_tail hS (by simp), fun j => by simp [ids_fr], fun x hx J J' hJ => ?_⟩
        rw [if_neg (by decide)] at hJ; subst hJ
        have : wrap64 (p * x i + c) ≠ 0 := fr_ne (hx i) (hF (.fr i p c) (by simp))
        show VEff.ok (decide (wrap64 (p * x i + c) ≠ 0)) [] 21 _ _ = _
        rw [decide_eq_true this]
      · cases h

theorem dstep1 (hF : ∀ d ∈ D, d.Fine) (hS : D ≠ [] → Dis D) (hi : ∀ i ∈ ids D, i < rd) (h : aop inp0 1 (D.map Dat.elt) rd = some (q', rd', f)) : rd' = rd + 1 ∧ ∃ D', DStep 1 rd D D' q' f := by
  have h : some (D.map Dat.elt ++ [inp0 rd], rd + 1, true) = some (q', rd', f) := h
  cases h
  have hd : ∀ i, (rdD rd).id = some i → i ∉ ids D := fun i h1 h2 => by
    have := (rdD_free.1 h1).2; have := hi i h2; omega
  refine ⟨rfl, D ++ [rdD rd], by simp [rdD_elt], by simp, fun d h => ?_, ?_, fun i => ?_, fun x _ J J' hJ => ?_⟩
  · rcases List.mem_append.1 h with h | h
    · exact hF d h
    · rw [List.mem_singleton.1 h]; exact rdD_fine rd
  · by_cases h0 : D = []
    · subst h0; exact dis_of (by simp) (nodup_snoc (D := []) List.nodup_nil hd)
    · exact dis_snoc (hS h0) hd
  · rw [ids_app, List.mem_append, ids_one, rdD_free]; simp
  · rw [if_pos rfl] at hJ
    obtain ⟨ch, rfl, h2⟩ := hJ
    show VEff.ok true [] 21 (ins 21 (ch.toNat : Int) (D.map (Dat.val x))) J' = _
    rw [h2]; simp [ins]

theorem dstep3 (hF : ∀ d ∈ D, d.Fine) (hS : D ≠ [] → Dis D) (h : aop inp0 3 (D.map Dat.elt) rd = some (q', rd', f)) : rd' = rd ∧ ∃ D', DStep 3 rd D D' q' f := by
  cases D with
  | nil => cases h
  | cons a t =>
    have h : some (a.elt :: a.elt :: t.map Dat.elt, rd, true) = some (q', rd', f) := h
    cases h
    refine ⟨rfl, a :: a :: t, rfl, by simp, fun d hd => hF d (by simpa using hd), ?_, fun i => ?_, fun x _ J J' hJ => ?_⟩
    · obtain ⟨n, b, r, e, h⟩ := hS (by simp)
      have hab : a = b := by cases n <;> cases e <;> rfl
      subst hab
      exact ⟨n+1, a, r, by rw [e]; rfl, h⟩
    · cases a with | con c => simp [ids_con] | fr j p c => simp [ids_fr]
    · rw [if_neg (by decide)] at hJ; subst hJ; rfl

theorem dstep4 (hF : ∀ d ∈ D, d.Fine) (h0 : D ≠ []) (hS : D ≠ [] → Dis D) (h : aop inp0 4 (D.map Dat.elt) rd = some (q', rd', f)) : rd' = rd ∧ ∃ D', DStep 4 rd D D' q' f := by
  have h : some (D.map Dat.elt, rd, true) = some (q', rd', f) := by
    cases D with | nil => exact h | cons a t => cases a <;> exact h
  cases h
  refine ⟨rfl, D, rfl, h0, hF, hS h0, fun i => by simp, fun x _ J J' hJ => ?_⟩
  rw [if_neg (by decide)] at hJ; subst hJ; rfl

/-- 둘을 빼서 뒤로 보내는 경우를 한데 묶는다 -/
theorem push2 {a b v : Dat} {r} (hF : ∀ d ∈ a :: b :: r, d.Fine) (hv : v.Fine) (hd : Dis (r ++ [v])) (hi : ∀ i, i ∈ ids (r ++ [v]) ↔ i ∈ ids (a :: b :: r))
    (hx : ∀ x : Nat → Int, (∀ i, x i % 2 = 1) → wrap64 (b.val x - a.val x) = v.val x) : DStep 2 rd (a :: b :: r) (r ++ [v]) (r.map Dat.elt ++ [v.elt]) true := by
  refine ⟨by simp, by simp, fun d h => ?_, hd, fun i => by simp [hi], fun x hxo J J' hJ => ?_⟩
  · rcases List.mem_append.1 h with h | h
    · exact hF d (by simp [h])
    · rw [List.mem_singleton.1 h]; exact hv
  · rw [if_neg (by decide)] at hJ; subst hJ
    show VEff.ok true [] 21 (ins 21 (wrap64 (b.val x - a.val x)) (r.map (Dat.val x))) _ = _
    rw [hx x hxo]; simp [ins]

theorem dstep2 (hF : ∀ d ∈ D, d.Fine) (hS : D ≠ [] → Dis D) (h : aop inp0 2 (D.map Dat.elt) rd = some (q', rd', f)) : rd' = rd ∧ ∃ D', DStep 2 rd D D' q' f := by
  match D, hF, hS, h with
  | [], _, _, h => cases h
  | [a], hF, hS, h =>
    have h : some ([a.elt], rd, false) = some (q', rd', f) := by cases a <;> exact h
    cases h
    refine ⟨rfl, [a], rfl, by simp, hF, hS (by simp), fun i => by simp, fun x _ J J' hJ => ?_⟩
    rw [if_neg (by decide)] at hJ; subst hJ; rfl
  | a :: b :: r, hF, hS, h =>
    have hS := hS (by simp)
    have fa := hF a (by simp)
    have fb := hF b (by simp)
    have h0 : (Dat.con 0).Fine := rfl
    have con0 : ∀ i, (Dat.con 0).id = some i → i ∉ ids r := fun i hi => by cases hi
    cases a with
    | con c =>
      cases b with
      | con d =>
        have h : some (r.map Dat.elt ++ [.con (wrap64 (d - c))], rd, true) = some (q', rd', f) := h
        cases h
        have cn : ∀ i, (Dat.con (wrap64 (d - c))).id = some i → i ∉ ids r := fun i hi => by cases hi
        refine ⟨rfl, _, push2 hF (v := .con (wrap64 (d - c))) ?_ ?_ (fun i => ?_) (fun x _ => rfl)⟩
        · have fa : c % 2 = 0 := fa
          have fb : d % 2 = 0 := fb
          show wrap64 (d - c) % 2 = 0
          unfold wrap64; omega
        · by_cases hr : r = []
          · subst hr; exact dis_of (by simp) List.nodup_nil
          · exact dis_snoc (dis_tail (dis_tail hS (by simp)) hr) cn
        · rw [ids_app]; simp [ids_con]; intro h; cases h
      | fr j p e =>
        have h : some (r.map Dat.elt ++ [.fr j], rd, true) = some (q', rd', f) := h
        cases h
        have nd : (ids (.fr j p e :: r)).Nodup := by
          rcases dis_front hS with ⟨_, h⟩ | h
          · cases h
          · exact h
        have nd' := List.nodup_cons.1 nd
        refine ⟨rfl, _, push2 hF (v := .fr j p (e - c)) ?_ ?_ (fun i => ?_) (fun x _ => ?_)⟩
        · have fa : c % 2 = 0 := fa
          exact ⟨fb.1, by have := fb.2; omega⟩
        · exact dis_of (by simp) (nodup_snoc nd'.2 fun i hi => by cases hi; exact nd'.1)
        · rw [ids_app, List.mem_append, ids_one, ids_con, ids_fr, List.mem_cons]
          constructor
          · rintro (h | h)
            · exact .inr h
            · cases h; exact .inl rfl
          · rintro (h | h)
            · subst h; exact .inr rfl
            · exact .inl h
        · show wrap64 (wrap64 (p * x j + e) - c) = wrap64 (p * x j + (e - c))
          rw [wrap_r]; congr 1; omega
    | fr i p c =>
      cases b with
      | con d =>
        have h : some (r.map Dat.elt ++ [.fr i], rd, true) = some (q', rd', f) := h
        cases h
        have nd : (ids (.fr i p c :: .con d :: r)).Nodup := by
          rcases dis_front hS with ⟨_, h⟩ | h
          · cases h
          · exact h
        have nd' := List.nodup_cons.1 nd
        refine ⟨rfl, _, push2 hF (v := .fr i (-p) (d - c)) ?_ ?_ (fun j => ?_) (fun x _ => ?_)⟩
        · have fb : d % 2 = 0 := fb
          refine ⟨?_, by have := fa.2; omega⟩
          rcases fa.1 with e | e <;> subst e <;> simp
        · exact dis_of (by simp) (nodup_snoc (D := r) nd'.2 fun j hj => by cases hj; exact nd'.1)
        · rw [ids_app, List.mem_append, ids_one, ids_fr, List.mem_cons, ids_con]
          constructor
          · rintro (h | h)
            · exact .inr h
            · cases h; exact .inl rfl
          · rintro (h | h)
            · subst h; exact .inr rfl
            · exact .inl h
        · show wrap64 (d - wrap64 (p * x i + c)) = wrap64 (-p * x i + (d - c))
          rw [wrap_l, Int.neg_mul]; congr 1; omega
      | fr j p' c' =>
        have h9 : (if i = j ∧ (r.map Dat.elt).head? = some (.fr i) then some (r.map Dat.elt ++ [.con 0], rd, true) else none) = some (q', rd', f) := h
        by_cases hc : i = j ∧ (r.map Dat.elt).head? = some (.fr i)
        · rw [if_pos hc] at h9
          obtain ⟨rfl, hh⟩ := hc
          cases h9
          have e1 : Dat.fr i p' c' = .fr i p c := by
            rcases dis_front hS with ⟨_, h⟩ | h
            · exact (List.cons.inj h).1
            · exact absurd (List.mem_cons_self ..) (List.nodup_cons.1 h).1
          cases e1
          have hS2 := dis_tail hS (by simp)
          obtain ⟨r', rfl⟩ : ∃ r', r = .fr i p c :: r' := by
            rcases dis_front hS2 with h | h
            · exact h
            · exfalso
              cases r with
              | nil => cases hh
              | cons b r =>
                cases b with
                | con _ => cases hh
                | fr j _ _ => cases hh; exact (List.nodup_cons.1 h).1 (List.mem_cons_self ..)
          refine ⟨rfl, _, push2 hF (v := .con 0) h0 (dis_snoc (dis_tail hS2 (by simp)) con0) (fun j => ?_) (fun x _ => ?_)⟩
          · rw [ids_app, show ids [Dat.con 0] = [] from rfl]; simp [ids_fr]
          · show wrap64 (wrap64 (p * x i + c) - wrap64 (p * x i + c)) = 0
            rw [Int.sub_self]; exact wrap_zero
        · rw [if_neg hc] at h9; cases h9

/-- **명령 하나.** `World` 의 큐가 q' 으로 가면 실제 큐도 그것과 맞는 D' 으로 간다. -/
theorem dstep {c} (hc : c < 5) (hF : ∀ d ∈ D, d.Fine) (hS : D ≠ [] → Dis D) (h0 : D = [] → c = 1) (hi : ∀ i ∈ ids D, i < rd)
    (h : aop inp0 c (D.map Dat.elt) rd = some (q', rd', f)) : rd' = (if c = 1 then rd + 1 else rd) ∧ ∃ D', DStep c rd D D' q' f := by
  match c, hc, h0, h with
  | 0, _, _, h => exact dstep0 hF hS h
  | 1, _, _, h => exact dstep1 hF hS hi h
  | 2, _, _, h => exact dstep2 hF hS h
  | 3, _, _, h => exact dstep3 hF hS h
  | 4, _, h0, h => exact dstep4 hF (fun e => by cases h0 e) hS h
  | n+5, hc, _, _ => omega

end Aheui
#print axioms Aheui.dstep
