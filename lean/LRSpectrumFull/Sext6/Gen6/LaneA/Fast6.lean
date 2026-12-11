import LRSpectrumFull.Sext6.Gen6.Check6
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Gen6 lane A: soundness of the fast path of `Check6` (2026-12-10, in progress)

Continuation-style evaluators on pairs of naturals (`dotP`, `quadP`, `sDot`, `term`, `sAddMul`) compute the integer
values of their signed counterparts. Generic in the class length (top m = 5, rep m = 4, node m = 3).
-/

namespace Gen6.Fast

open Gen6

/-- integer value of a pair -/
def pv (x : Nat × Nat) : Int := (x.1 : Int) - x.2

/-- signed dot product of pair lists (zip semantics) -/
def dotI : List (Nat × Nat) → List (Nat × Nat) → Int
  | x :: xs, b :: bs => pv x * pv b + dotI xs bs
  | _, _ => 0

theorem dotP_spec {α : Sort _} (xs bs : List (Nat × Nat)) (k : Nat → Nat → α) :
    ∃ p n : Nat, (p : Int) - n = dotI xs bs ∧ dotP xs bs k = k p n := by
  induction xs generalizing bs k with
  | nil => exact ⟨0, 0, by cases bs <;> simp [dotI], by cases bs <;> rfl⟩
  | cons x xs ih =>
    cases bs with
    | nil => exact ⟨0, 0, by simp [dotI], rfl⟩
    | cons b bs =>
      obtain ⟨p, n, hv, he⟩ := ih bs (fun p n =>
        force (Nat.add p (Nat.add (Nat.mul x.1 b.1) (Nat.mul x.2 b.2))) fun p' =>
        force (Nat.add n (Nat.add (Nat.mul x.1 b.2) (Nat.mul x.2 b.1))) fun n' => k p' n')
      refine ⟨p + (x.1 * b.1 + x.2 * b.2), n + (x.1 * b.2 + x.2 * b.1), ?_, ?_⟩
      · simp only [dotI, pv]; push_cast; rw [← hv]; ring
      · simp only [dotP]; rw [he]; simp only [force_eq]; rfl

theorem sDot_spec {α : Sort _} (xs bs : List (Nat × Nat)) (k : Nat → Nat → α) :
    ∃ p n : Nat, (p : Int) - n = dotI xs bs ∧ sDot xs bs k = k p n := by
  induction xs generalizing bs k with
  | nil => exact ⟨0, 0, by cases bs <;> simp [dotI], by cases bs <;> rfl⟩
  | cons x xs ih =>
    cases bs with
    | nil => exact ⟨0, 0, by simp [dotI], rfl⟩
    | cons b bs =>
      obtain ⟨p, n, hv, he⟩ := ih bs (fun p n =>
        force (Nat.add p (Nat.add (Nat.mul x.1 b.1) (Nat.mul x.2 b.2))) fun p' =>
        force (Nat.add n (Nat.add (Nat.mul x.1 b.2) (Nat.mul x.2 b.1))) fun n' => k p' n')
      refine ⟨p + (x.1 * b.1 + x.2 * b.2), n + (x.1 * b.2 + x.2 * b.1), ?_, ?_⟩
      · simp only [dotI, pv]; push_cast; rw [← hv]; ring
      · simp only [sDot]; rw [he]; simp only [force_eq]; rfl

theorem term_spec {α : Sort _} (ap an up un vp vn : Nat) (k : Nat → Nat → α) :
    ∃ tp tn : Nat, (tp : Int) - tn = ((ap : Int) - an) * ((up : Int) - un) * ((vp : Int) - vn) ∧
      term ap an up un vp vn k = k tp tn := by
  refine ⟨(ap * up + an * un) * vp + (ap * un + an * up) * vn,
    (ap * up + an * un) * vn + (ap * un + an * up) * vp, ?_, ?_⟩
  · push_cast; ring
  · simp only [term, force_eq]; rfl

theorem sAddMul_spec {α : Sort _} (a c w : Nat × Nat) (k : Nat → Nat → α) :
    ∃ p n : Nat, (p : Int) - n = pv a + pv c * pv w ∧ sAddMul a c w k = k p n := by
  refine ⟨a.1 + (c.1 * w.1 + c.2 * w.2), a.2 + (c.1 * w.2 + c.2 * w.1), ?_, ?_⟩
  · simp only [pv]; push_cast; ring
  · simp only [sAddMul, force_eq]; rfl

/-- integer value of `quadP`: `Σ_t pv(a_t) c_i c_j` over the adjT terms -/
def quadI (c : List (Nat × Nat)) : List (Nat × Nat × Nat × Nat) → Int
  | [] => 0
  | t :: ts => ((t.1 : Int) - t.2.1) * pv (c.getD t.2.2.1 (0, 0)) * pv (c.getD t.2.2.2 (0, 0)) + quadI c ts

theorem quadP_spec {α : Sort _} (c : List (Nat × Nat)) (ts : List (Nat × Nat × Nat × Nat)) (k : Nat → Nat → α) :
    ∃ p n : Nat, (p : Int) - n = quadI c ts ∧ quadP c ts k = k p n := by
  induction ts generalizing k with
  | nil => exact ⟨0, 0, by simp [quadI], rfl⟩
  | cons t ts ih =>
    set ci := c.getD t.2.2.1 (0, 0) with hci
    set cj := c.getD t.2.2.2 (0, 0) with hcj
    obtain ⟨p, n, hv, he⟩ := ih (fun p n =>
      term t.1 t.2.1 ci.1 ci.2 cj.1 cj.2 fun tp tn =>
      force (Nat.add p tp) fun p' => force (Nat.add n tn) fun n' => k p' n')
    refine ⟨p + ((t.1 * ci.1 + t.2.1 * ci.2) * cj.1 + (t.1 * ci.2 + t.2.1 * ci.1) * cj.2),
      n + ((t.1 * ci.1 + t.2.1 * ci.2) * cj.2 + (t.1 * ci.2 + t.2.1 * ci.1) * cj.1), ?_, ?_⟩
    · simp only [quadI, pv, ← hci, ← hcj]; push_cast; rw [← hv]; ring
    · simp only [quadP]; rw [← hci, ← hcj, he]; simp only [term, force_eq]; rfl

/-! ## integer classes as pairs -/

def pn (x : Int) : Nat × Nat := (pos x, neg x)

theorem pv_pn (x : Int) : pv (pn x) = x := by
  simp only [pv, pn, pos, neg]; omega

theorem dotI_pn (x y : List Int) : dotI (x.map pn) (y.map pn) = dot x y := by
  induction x generalizing y with
  | nil => cases y <;> rfl
  | cons a x ih => cases y with
    | nil => rfl
    | cons b y => simp only [List.map_cons, dotI, dot, pv_pn, ih]

theorem natAbs_pn (x : Int) : (pn x).1 + (pn x).2 = x.natAbs := by
  simp only [pn, pos, neg]; omega

theorem gcdP_pn (x : List Int) : gcdP (x.map pn) = gcdL x := by
  simp only [gcdP, gcdL, List.foldl_map]
  congr 1; funext g a; rw [Nat.add_eq, natAbs_pn]

/-- `distP` is the distance to `M ℤ` -/
theorem distP_val (p n M : Nat) (hM : 0 < M) : (distP p n M : Int) = dist ((p : Int) - n) M := by
  simp only [distP, force_eq, dist]
  have hMi : (0 : Int) < M := by exact_mod_cast hM
  have key : (((p + n * (M - 1)) % M : Nat) : Int) = ((p : Int) - n) % M := by
    rw [Int.natCast_mod]
    have : ((p + n * (M - 1) : Nat) : Int) = ((p : Int) - n) + n * M := by
      push_cast [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hM))]
      ring
    rw [this, Int.add_mul_emod_self_right]
  have hlt : (p + n * (M - 1)) % M < M := Nat.mod_lt _ hM
  show ((min ((p + n * (M - 1)) % M) (M - (p + n * (M - 1)) % M) : Nat) : Int) = _
  rw [Nat.cast_min, Nat.cast_sub hlt.le, key]

/-- the rounded (S) offset of an integer `s` (units 2⁻⁴⁰ → 2⁻³⁰) -/
def uS (s : Int) : Nat := ((dist s 1099511627776).toNat + 1023) / 1024

theorem distP_uS (p n : Nat) : (distP p n 1099511627776 + 1023) / 1024 = uS ((p : Int) - n) := by
  unfold uS; congr 2
  have := distP_val p n 1099511627776 (by norm_num)
  push_cast at this
  omega

/-- integer reading of `sSurvG` -/
theorem sSurvG_of (SD p3D N : Nat) (c : List (Nat × Nat)) (bl : List (Nat × Nat) × Nat)
    (h : bl.2 * N < SD + p3D * (uS (dotI c bl.1) * uS (dotI c bl.1))) : sSurvG SD p3D N c bl = true := by
  obtain ⟨sp, sn, hv, he⟩ := dotP_spec (α := Bool) c bl.1 fun sp sn =>
    force (Nat.div (Nat.add (distP sp sn 1099511627776) 1023) 1024) fun u =>
    Nat.blt (Nat.mul bl.2 N) (Nat.add SD (Nat.mul p3D (Nat.mul u u)))
  have hu : Nat.div (Nat.add (distP sp sn 1099511627776) 1023) 1024 = uS (dotI c bl.1) := by
    rw [← hv]; exact distP_uS sp sn
  simp only [sSurvG]; rw [he, force_eq, hu]
  simpa [Nat.blt_eq] using h

/-- **`keepF` from integer tests.** With `N = cᵀ adj c` (on the adjT terms) and `a = dist(c·ab, D)`. -/
theorem keepF_of (b : List (List Int)) (J : List (Nat × List Int)) (F : NF) (x : List Int)
    (h : quadI (x.map pn) F.adjT < 0 ∨
      (F.rE * (quadI (x.map pn) F.adjT).toNat < F.tell ∧ F.tr ≤ 4 * F.Dm * (quadI (x.map pn) F.adjT).toNat ∧
       gcdL x = 1 ∧
       F.dd ≤ (quadI (x.map pn) F.adjT).toNat * F.Dm + (dist (dotI (x.map pn) F.ab) F.D).toNat *
         (dist (dotI (x.map pn) F.ab) F.D).toNat ∧
       uKeep b J x = true ∧
       ∀ bl ∈ F.bs, bl.2 * (quadI (x.map pn) F.adjT).toNat <
         F.SD + F.p3D * (uS (dotI (x.map pn) bl.1) * uS (dotI (x.map pn) bl.1)))) (hD : 0 < F.D) :
    keepF b J F (x.map pn) = true := by
  obtain ⟨Np, Nn, hNv, hNe⟩ := quadP_spec (α := Bool) (x.map pn) F.adjT fun Np Nn =>
    Nat.blt Np Nn ||
    (force (Nat.sub Np Nn) fun N =>
      Nat.blt (Nat.mul F.rE N) F.tell && Nat.ble F.tr (Nat.mul (Nat.mul 4 F.Dm) N) &&
      Nat.beq (gcdP (x.map pn)) 1 &&
      (dotP (x.map pn) F.ab fun Ap An => force (distP Ap An F.D) fun a =>
        Nat.ble F.dd (Nat.add (Nat.mul N F.Dm) (Nat.mul a a))) &&
      uKeep b J ((x.map pn).map toI) &&
      F.bs.all (sSurvG F.SD F.p3D N (x.map pn)))
  unfold keepF; rw [hNe]
  rw [← hNv] at h
  by_cases hlt : Np < Nn
  · simp [Nat.blt_eq, hlt]
  rcases h with hneg | ⟨h1, h2, h3, h4, h5, h6⟩
  · omega
  have ht : ((Np : Int) - Nn).toNat = Nat.sub Np Nn := by
    show _ = Np - Nn; omega
  rw [ht] at h1 h2 h4 h6
  have hbl : Nat.blt Np Nn = false := by
    cases h : Nat.blt Np Nn
    · rfl
    · exact absurd (Nat.blt_eq ▸ h) hlt
  obtain ⟨Ap, An, hAv, hAe⟩ := dotP_spec (α := Bool) (x.map pn) F.ab fun Ap An => force (distP Ap An F.D) fun a =>
      Nat.ble F.dd (Nat.add (Nat.mul (Nat.sub Np Nn) F.Dm) (Nat.mul a a))
  have hmt : (x.map pn).map toI = x := by
    rw [List.map_map]; conv_rhs => rw [← List.map_id x]
    apply List.map_congr_left; intro a _
    simp only [Function.comp_apply, toI, pn, pos, neg, Int.subNatNat_eq_coe, id]; omega
  have hd : (distP Ap An F.D : Int) = dist (dotI (x.map pn) F.ab) F.D := by
    rw [distP_val _ _ _ hD, hAv]
  have hdn : distP Ap An F.D = (dist (dotI (x.map pn) F.ab) F.D).toNat := by omega
  rw [hbl, Bool.false_or, force_eq, hAe, force_eq, hmt, gcdP_pn, h3, h5]
  simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq, List.all_eq_true, hdn]
  refine ⟨⟨⟨⟨⟨h1, ?_⟩, rfl⟩, h4⟩, trivial⟩, fun bl hb => sSurvG_of _ _ _ _ _ (h6 bl hb)⟩
  simpa [Nat.mul_eq] using h2

/-! ## `mkAdjT` computes the quadratic form `xᵀ A x` for symmetric `A` -/

theorem quadI_append (c : List (Nat × Nat)) (l1 l2 : List (Nat × Nat × Nat × Nat)) :
    quadI c (l1 ++ l2) = quadI c l1 + quadI c l2 := by
  induction l1 with
  | nil => simp [quadI]
  | cons t ts ih => simp only [List.cons_append, quadI, ih]; ring

theorem quadI_flatMap {β : Type} (c : List (Nat × Nat)) (l : List β) (f : β → List (Nat × Nat × Nat × Nat)) :
    quadI c (l.flatMap f) = (l.map fun b => quadI c (f b)).sum := by
  induction l with
  | nil => simp [quadI]
  | cons b l ih => simp [List.flatMap_cons, quadI_append, ih]

theorem quadI_map {β : Type} (c : List (Nat × Nat)) (l : List β) (f : β → Nat × Nat × Nat × Nat) :
    quadI c (l.map f) = (l.map fun b => ((f b).1 - (f b).2.1 : Int) * pv (c.getD (f b).2.2.1 (0, 0)) *
      pv (c.getD (f b).2.2.2 (0, 0))).sum := by
  induction l with
  | nil => simp [quadI]
  | cons b l ih => simp [quadI, ih]

/-- entry access -/
def ent (A : List (List Int)) (i j : Nat) : Int := (A.getD i []).getD j 0

theorem pv_getD_pn (x : List Int) (i : Nat) : pv ((x.map pn).getD i (0, 0)) = x.getD i 0 := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases x[i]? with
  | none => simp [pv]
  | some a => exact pv_pn a

/-- `quadI` of `mkAdjT`, as a double sum over `i ≤ j` -/
theorem quadI_mkAdjT (A : List (List Int)) (m : Nat) (x : List Int) :
    quadI (x.map pn) (mkAdjT A m) =
      ∑ i ∈ Finset.range m, ∑ j ∈ (Finset.range m).filter (i ≤ ·),
        (if i = j then ent A i j else 2 * ent A i j) * x.getD i 0 * x.getD j 0 := by
  unfold mkAdjT
  have hr : (List.range m).toFinset = Finset.range m := by ext; simp
  rw [quadI_flatMap, ← List.sum_toFinset _ (List.nodup_range), hr]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [quadI_map, ← List.sum_toFinset _ ((List.nodup_range).filter _)]
  have : ((List.range m).filter (fun j => decide (i ≤ j))).toFinset = (Finset.range m).filter (i ≤ ·) := by
    ext j; simp
  rw [this]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [pv_getD_pn, ent]
  have e : ∀ z : Int, ((pos z : Nat) : Int) - (neg z : Nat) = z := fun z => by simp [pos, neg]; omega
  split_ifs <;> simp only [e]

/-- symmetric double sum: `Σ_{i ≤ j} (i=j ? a : 2a) x_i x_j = Σ_i Σ_j a_ij x_i x_j` -/
theorem upper_sum_eq (m : Nat) (a : Nat → Nat → Int) (hs : ∀ i j, a i j = a j i) (x : Nat → Int) :
    ∑ i ∈ Finset.range m, ∑ j ∈ (Finset.range m).filter (i ≤ ·),
        (if i = j then a i j else 2 * a i j) * x i * x j =
      ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m, a i j * x i * x j := by
  induction m with
  | zero => simp
  | succ m ih =>
    have split : ∀ i ∈ Finset.range m, ((Finset.range (m + 1)).filter (i ≤ ·)) =
        insert m ((Finset.range m).filter (i ≤ ·)) := by
      intro i hi; ext j; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert] at hi ⊢; omega
    rw [Finset.sum_range_succ, Finset.sum_congr rfl fun i hi => by rw [split i hi]]
    have hlast : (Finset.range (m + 1)).filter (m ≤ ·) = {m} := by
      ext j; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]; omega
    rw [hlast, Finset.sum_singleton, if_pos rfl]
    have hins : ∀ i ∈ Finset.range m,
        ∑ j ∈ insert m ((Finset.range m).filter (i ≤ ·)), (if i = j then a i j else 2 * a i j) * x i * x j =
        2 * a i m * x i * x m + ∑ j ∈ (Finset.range m).filter (i ≤ ·),
          (if i = j then a i j else 2 * a i j) * x i * x j := by
      intro i hi
      rw [Finset.sum_insert (by simp)]
      simp only [Finset.mem_range] at hi
      rw [if_neg (by omega)]
    rw [Finset.sum_congr rfl hins, Finset.sum_add_distrib, ih]
    rw [Finset.sum_range_succ, Finset.sum_congr rfl fun i _ => Finset.sum_range_succ _ _]
    rw [Finset.sum_add_distrib, Finset.sum_range_succ]
    have hsym : ∑ i ∈ Finset.range m, a m i * x m * x i = ∑ i ∈ Finset.range m, a i m * x i * x m :=
      Finset.sum_congr rfl fun i _ => by rw [hs]; ring
    rw [hsym]
    have : ∑ i ∈ Finset.range m, 2 * a i m * x i * x m =
        ∑ i ∈ Finset.range m, a i m * x i * x m + ∑ i ∈ Finset.range m, a i m * x i * x m := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ => by ring
    rw [this]; ring

end Gen6.Fast
