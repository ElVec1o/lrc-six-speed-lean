import LRSpectrumFull.Sext6.Gen6.LaneB.CheckX6

/-!
# Lane B, n = 6: U at node leaves and depth-3 nodes   (2026-12-10)

* `uKeep_neg6` — U is invariant under `c ↦ -c` (port of Gen5 `uKeep_neg`).
* `leaf_fateU6` — `leaf_fate6` with U stated on the leaf class of `hs 4` (either sign): `keepI2` outright.
* `leaf_norm6` — a signed permutation fixing `hs 0..3` puts the leaf class of `hs 4` into U normal form.
* `node_norm6` — a signed permutation fixing `hs 0..2` puts the node class of `hs 3` into U normal form.
-/

namespace Gen6

open Matrix RealInnerProductSpace

theorem dot_neg_right6 : ∀ (a b : List Int), dot a (b.map Neg.neg) = -dot a b
  | [], _ => by simp [dot]
  | _ :: _, [] => by simp [dot]
  | x :: xs, y :: ys => by simp only [List.map_cons, dot, dot_neg_right6 xs ys]; ring

theorem dot_neg_left6 : ∀ (a b : List Int), dot (a.map Neg.neg) b = -dot a b
  | [], _ => by simp [dot]
  | _ :: _, [] => by simp [dot]
  | x :: xs, y :: ys => by simp only [List.map_cons, dot, dot_neg_left6 xs ys]; ring

theorem signFirst_neg6 : ∀ l : List Int, signFirst (l.map Neg.neg) = -signFirst l
  | [] => rfl
  | x :: xs => by
    simp only [List.map_cons, signFirst, neg_eq_zero]
    by_cases hx : x = 0
    · simp [hx, signFirst_neg6 xs]
    · simp only [hx, if_false]
      by_cases hp : 0 < x
      · simp [hp]; omega
      · simp [hp]; omega

theorem nonincAbs_neg6 : ∀ l : List Int, nonincAbs (l.map Neg.neg) = nonincAbs l
  | [] => rfl
  | [_] => rfl
  | a :: b :: rest => by
    have := nonincAbs_neg6 (b :: rest)
    simp only [List.map_cons] at this ⊢
    simp only [nonincAbs, Int.natAbs_neg, this]

theorem uKeep_neg6 (b : List (List Int)) (J : List (Nat × List Int)) (c : List Int) :
    uKeep b J (c.map Neg.neg) = uKeep b J c := by
  cases J with
  | nil => rfl
  | cons p J' =>
    simp only [uKeep]
    have hhs : (p :: J').map (fun p => dot p.2 (c.map Neg.neg)) = ((p :: J').map fun p => dot p.2 c).map Neg.neg := by
      simp [dot_neg_right6]
    rw [hhs]
    set hs := (p :: J').map fun p => dot p.2 c
    have hred : (List.range (c.map Neg.neg).length).map (fun i => (c.map Neg.neg).getD i 0 -
        dot (hs.map Neg.neg) ((p :: J').map fun p => (b.getD i []).getD p.1 0)) =
        ((List.range c.length).map fun i => c.getD i 0 - dot hs ((p :: J').map fun p => (b.getD i []).getD p.1 0)).map
          Neg.neg := by
      rw [List.length_map]
      conv_rhs => rw [List.map_map]
      refine List.map_congr_left fun i hi => ?_
      rw [List.mem_range] at hi
      simp only [Function.comp_apply, dot_neg_left6, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_eq_getElem hi, Option.map_some, Option.getD_some]
      ring
    rw [hred, signFirst_neg6, nonincAbs_neg6]
    set sg := signFirst ((List.range c.length).map fun i =>
      c.getD i 0 - dot hs ((p :: J').map fun p => (b.getD i []).getD p.1 0))
    simp only [neg_eq_zero, List.all_map, Function.comp_def, neg_mul_neg]
    split_ifs
    · simp only [Left.nonneg_neg_iff, Left.neg_nonpos_iff, Bool.or_comm]
    · rfl


theorem leaf_fateU6 (R : Rep6) (hR : repDataOK R = true) (v : Fin 6 → ℤ) (hv : v ≠ 0) (hs : ℕ → Fin 6 → ℤ)
    (hF : Gen5.Flag.IsFlag v hs) (h0 : hs 0 = LV R.h1 6) (h1 : hs 1 = LV R.h2 6)
    (N4 : Int) (P : Node3)
    (hP : node3DataOK R [(LM R.b 4 6 *ᵥ hs 2) 0, (LM R.b 4 6 *ᵥ hs 2) 1, (LM R.b 4 6 *ᵥ hs 2) 2,
      (LM R.b 4 6 *ᵥ hs 2) 3] N4 P = true) (L : Leaf)
    (hL : leafOK P [(LM P.b 3 6 *ᵥ hs 3) 0, (LM P.b 3 6 *ᵥ hs 3) 1, (LM P.b 3 6 *ᵥ hs 3) 2]
      (quad P.adj [(LM P.b 3 6 *ᵥ hs 3) 0, (LM P.b 3 6 *ᵥ hs 3) 1, (LM P.b 3 6 *ᵥ hs 3) 2]) L = true)
    (hpp : ∀ k, k < 4 → L.pp.getD k 0 < L.poly.length)
    (hNL : ¬ ∃ t : ℝ, ∀ j, (1 : ℝ) / 6 ≤ Gen5.Flag.dZ ((v j : ℝ) * t))
    (hU : uKeep (leafData P.b P.D L).bp L.J
      [(LM (leafData P.b P.D L).bp 2 6 *ᵥ hs 4) 0, (LM (leafData P.b P.D L).bp 2 6 *ᵥ hs 4) 1] = true) :
    ∃ c1 c2 : Int, (0 < c1 ∨ (c1 = 0 ∧ 0 < c2)) ∧ c1.natAbs ≤ L.e1 ∧ c2.natAbs ≤ L.e2 ∧
      keepI2 L (leafData P.b P.D L) c1 c2 ∧
      ∃ lam : ℝ, lam ≠ 0 ∧ ∀ j : Fin 6, (v j : ℝ) = lam * ((lineVec (leafData P.b P.D L).bp c1 c2).getD j 0 : ℤ) := by
  have hL' := hL
  simp only [leafOK, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hL'
  obtain ⟨⟨⟨hM, hy⟩, hyc⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨-, hbord⟩, hX⟩, -⟩, hb⟩, hpo⟩, hbox⟩, -⟩, -⟩, -⟩⟩ := hL'
  obtain ⟨s, hs1, hnorm, lam, hlam0, hlam⟩ := leaf_line6 R hR v hv hs hF h0 h1 N4 P hP L.M hM
  have hbx := leaf_box6 R hR v hv hs hF h0 h1 N4 P hP L hM hb hpo hbox hpp hNL s hs1
  have hU' : uKeep (leafData P.b P.D L).bp L.J
      [s * (LM (leafData P.b P.D L).bp 2 6 *ᵥ hs 4) 0, s * (LM (leafData P.b P.D L).bp 2 6 *ᵥ hs 4) 1] = true := by
    rcases hs1 with rfl | rfl
    · simpa using hU
    · have := uKeep_neg6 (leafData P.b P.D L).bp L.J
        [(LM (leafData P.b P.D L).bp 2 6 *ᵥ hs 4) 0, (LM (leafData P.b P.D L).bp 2 6 *ᵥ hs 4) 1]
      simp only [List.map_cons, List.map_nil] at this
      simpa [this] using hU
  refine ⟨_, _, (by
    rcases hnorm with h | ⟨h, h'⟩
    · exact Or.inl h
    · exact Or.inr ⟨by simp only [leafData]; rw [h, mul_zero], h'⟩), hbx.1, hbx.2, ?_, lam, hlam0, hlam⟩
  exact ⟨leaf_gcd6 R hR v hs hF h0 h1 N4 P hP L hM hX s hs1,
    leaf_poly6 R hR v hv hs hF h0 h1 N4 P hP L hM hpo hNL s hs1,
    Or.inr ⟨leaf_ball6 R hR v hv hs hF h0 h1 N4 P hP L hM hb hNL s hs1, leaf_R6 R hR v hs hF h0 h1 N4 P hP L hM s hs1,
      leaf_rplus6 R hR v hs hF h0 h1 N4 P hP L hM hy hyc hbord s hs1, hU'⟩⟩

/-- the leaf class of `hs k`, `k ≤ 3`, vanishes -/
theorem leaf_class_zero6 (R : Rep6) (hR : repDataOK R = true) (v : Fin 6 → ℤ) (hs : ℕ → Fin 6 → ℤ)
    (hF : Gen5.Flag.IsFlag v hs) (h0 : hs 0 = LV R.h1 6) (h1 : hs 1 = LV R.h2 6)
    (N4 : Int) (P : Node3)
    (hP : node3DataOK R [(LM R.b 4 6 *ᵥ hs 2) 0, (LM R.b 4 6 *ᵥ hs 2) 1, (LM R.b 4 6 *ᵥ hs 2) 2,
      (LM R.b 4 6 *ᵥ hs 2) 3] N4 P = true) (M : List (List Int))
    (hM : mOK (rows3 P.g) M [(LM P.b 3 6 *ᵥ hs 3) 0, (LM P.b 3 6 *ᵥ hs 3) 1, (LM P.b 3 6 *ᵥ hs 3) 2]
      (quad P.adj [(LM P.b 3 6 *ᵥ hs 3) 0, (LM P.b 3 6 *ᵥ hs 3) 1, (LM P.b 3 6 *ᵥ hs 3) 2]) = true)
    (k : ℕ) (hk : k < 4) : LM (M.map fun r => vecMat r P.b) 2 6 *ᵥ hs k = 0 := by
  obtain ⟨Mc, hU, hBort, -, hMc, -⟩ := node_child6 R hR v hs hF h0 h1 N4 P hP M hM
  rw [hU, ← mulVec_mulVec]
  rcases (show k < 3 ∨ k = 3 by omega) with hk3 | rfl
  · rw [hBort k hk3, mulVec_zero]
  · exact hMc

theorem bp_shape6 (R : Rep6) (hR : repDataOK R = true) (hs : ℕ → Fin 6 → ℤ)
    (h0 : hs 0 = LV R.h1 6) (h1 : hs 1 = LV R.h2 6) (N4 : Int) (P : Node3)
    (hP : node3DataOK R [(LM R.b 4 6 *ᵥ hs 2) 0, (LM R.b 4 6 *ᵥ hs 2) 1, (LM R.b 4 6 *ᵥ hs 2) 2,
      (LM R.b 4 6 *ᵥ hs 2) 3] N4 P = true) (M : List (List Int)) (c : List Int) (N : Int)
    (hM : mOK (rows3 P.g) M c N = true) (hc : c.length = 3) :
    (M.map fun r => vecMat r P.b).length = 2 ∧ ∀ r ∈ (M.map fun r => vecMat r P.b), r.length = 6 := by
  obtain ⟨b0, b1, b2, hb3, lb0, -⟩ := node_setup6 R hR hs h0 h1 N4 P hP
  obtain ⟨hMl, -, -⟩ := mOK_parts _ _ _ _ hM
  have lPb0 : (P.b.headD []).length = 6 := by rw [hb3]; exact lb0
  refine ⟨by simp only [List.length_map]; omega, fun r hr => ?_⟩
  obtain ⟨m, -, rfl⟩ := List.mem_map.1 hr
  exact vecMat_length _ _ 6 lPb0

theorem dot_replicate_zero : ∀ (y : List Int) (d : ℕ), dot y (List.replicate d 0) = 0
  | [], _ => by simp [dot]
  | _ :: _, 0 => by simp [dot]
  | a :: y, d + 1 => by simp only [List.replicate_succ, dot, mul_zero, zero_add]; exact dot_replicate_zero y d

/-- generic: a signed permutation from `u_wlog_gen6` fixes every `x` whose class vanishes -/
theorem fix_of_cls_zero {d : ℕ} (hd : 0 < d) (b : List (List Int)) (hb : b.length = d)
    (hrow : ∀ r ∈ b, r.length = 6) (J : List (Nat × List Int)) (hJ : JOKg6 d b J) (x : Fin 6 → ℤ)
    (hx : LM b d 6 *ᵥ x = 0) : ∀ p ∈ J, ext6 x p.1 = 0 := by
  intro p hp
  obtain ⟨hy, hy2, hj⟩ := hJ.1 p hp
  have e := dotJ_gen6 hd b hb hrow p.2 p.1 hy hy2 hj x
  have hc : cls6 b d x = List.replicate d 0 := by
    apply List.ext_getElem
    · simp
    · intro n h1 h2
      simp only [cls6, List.getElem_ofFn, List.getElem_replicate, hx]; rfl
  rw [hc] at e
  have hz : dot p.2 (List.replicate d 0) = 0 := dot_replicate_zero p.2 d
  simp only [ext6, dif_pos hj]
  rw [← e, hz]

/-- U normal form at a node leaf, by a signed permutation fixing `hs 0..3`. -/
theorem leaf_norm6 (R : Rep6) (hR : repDataOK R = true) (v : Fin 6 → ℤ) (hs : ℕ → Fin 6 → ℤ)
    (hF : Gen5.Flag.IsFlag v hs) (h0 : hs 0 = LV R.h1 6) (h1 : hs 1 = LV R.h2 6)
    (N4 : Int) (P : Node3)
    (hP : node3DataOK R [(LM R.b 4 6 *ᵥ hs 2) 0, (LM R.b 4 6 *ᵥ hs 2) 1, (LM R.b 4 6 *ᵥ hs 2) 2,
      (LM R.b 4 6 *ᵥ hs 2) 3] N4 P = true) (L : Leaf)
    (hM : mOK (rows3 P.g) L.M [(LM P.b 3 6 *ᵥ hs 3) 0, (LM P.b 3 6 *ᵥ hs 3) 1, (LM P.b 3 6 *ᵥ hs 3) 2]
      (quad P.adj [(LM P.b 3 6 *ᵥ hs 3) 0, (LM P.b 3 6 *ᵥ hs 3) 1, (LM P.b 3 6 *ᵥ hs 3) 2]) = true)
    (hJ : JOKg6 2 (leafData P.b P.D L).bp L.J) :
    ∃ g : Gen5.Flag.SP 6, (∀ k, k < 4 → g.act (hs k) = hs k) ∧
      uKeep (leafData P.b P.D L).bp L.J
        [(LM (leafData P.b P.D L).bp 2 6 *ᵥ g.act (hs 4)) 0, (LM (leafData P.b P.D L).bp 2 6 *ᵥ g.act (hs 4)) 1] = true := by
  obtain ⟨hlen, hrow⟩ := bp_shape6 R hR hs h0 h1 N4 P hP L.M _ _ hM (by simp)
  have hbp : (leafData P.b P.D L).bp = L.M.map (fun r => vecMat r P.b) := rfl
  rw [← hbp] at hlen hrow
  obtain ⟨g, hfix, hU⟩ := u_wlog_gen6 (d := 2) (by norm_num) (leafData P.b P.D L).bp hlen hrow L.J hJ (hs 4)
  refine ⟨g, fun k hk => hfix _ (fix_of_cls_zero (by norm_num) _ hlen hrow L.J hJ _ ?_), ?_⟩
  · rw [hbp]; exact leaf_class_zero6 R hR v hs hF h0 h1 N4 P hP L.M hM k hk
  · have e : cls6 (leafData P.b P.D L).bp 2 (g.act (hs 4)) =
        [(LM (leafData P.b P.D L).bp 2 6 *ᵥ g.act (hs 4)) 0, (LM (leafData P.b P.D L).bp 2 6 *ᵥ g.act (hs 4)) 1] := by
      simp only [cls6, List.ofFn_succ, List.ofFn_zero]; rfl
    rw [← e]; exact hU

/-- U normal form at a depth-3 node, by a signed permutation fixing `hs 0..2`. -/
theorem node_norm6 (R : Rep6) (hR : repDataOK R = true) (hs : ℕ → Fin 6 → ℤ)
    (h0 : hs 0 = LV R.h1 6) (h1 : hs 1 = LV R.h2 6) (N4 : Int) (P : Node3)
    (hP : node3DataOK R [(LM R.b 4 6 *ᵥ hs 2) 0, (LM R.b 4 6 *ᵥ hs 2) 1, (LM R.b 4 6 *ᵥ hs 2) 2,
      (LM R.b 4 6 *ᵥ hs 2) 3] N4 P = true) :
    ∃ g : Gen5.Flag.SP 6, (∀ k, k < 3 → g.act (hs k) = hs k) ∧
      uKeep P.b P.J [(LM P.b 3 6 *ᵥ g.act (hs 3)) 0, (LM P.b 3 6 *ᵥ g.act (hs 3)) 1,
        (LM P.b 3 6 *ᵥ g.act (hs 3)) 2] = true := by
  obtain ⟨b0, b1, b2, hb3, lb0, lb1, lb2, hBort, -⟩ := node_setup6 R hR hs h0 h1 N4 P hP
  have hlen : P.b.length = 3 := by rw [hb3]; rfl
  have hrow : ∀ r ∈ P.b, r.length = 6 := by
    rw [hb3]; intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> assumption
  have hJ := jok_node6 R _ _ P hP
  obtain ⟨g, hfix, hU⟩ := u_wlog_gen6 (d := 3) (by norm_num) P.b hlen hrow P.J hJ (hs 3)
  refine ⟨g, fun k hk => hfix _ (fix_of_cls_zero (by norm_num) _ hlen hrow P.J hJ _ (hBort k (by omega))), ?_⟩
  have e : cls6 P.b 3 (g.act (hs 3)) =
      [(LM P.b 3 6 *ᵥ g.act (hs 3)) 0, (LM P.b 3 6 *ᵥ g.act (hs 3)) 1, (LM P.b 3 6 *ᵥ g.act (hs 3)) 2] := by
    simp only [cls6, List.ofFn_succ, List.ofFn_zero]; rfl
  rw [← e]; exact hU

end Gen6

#print axioms Gen6.uKeep_neg6
#print axioms Gen6.leaf_fateU6
#print axioms Gen6.leaf_norm6
#print axioms Gen6.node_norm6
