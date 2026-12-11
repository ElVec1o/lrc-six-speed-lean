import LRSpectrumFull.Sext6.Gen6.LaneB.LeafSetup6

/-!
# Lane B, n = 6, step 2: the leaf ball clause of `keepI2` at a depth-3 node   (2026-12-10)

`leaf_ball6`: if `v ≠ 0` is not lonely (threshold `1/6`) and the leaf ball passes `ballOK`, then
`4 r² adjN2 d (s U hs₄) < d.D 2⁶⁰`. Port of Gen5 `leaf_ball` (tail `Ico 4 5 = {4}`).
-/

namespace Gen6

open Matrix RealInnerProductSpace

theorem P40_real6 : ((P40 : ℤ) : ℝ) = 2 ^ 40 := by norm_num [P40]
theorem P60_real6 : ((P60 : ℤ) : ℝ) = 2 ^ 60 := by norm_num [P60]
theorem P20_real6 : ((P20 : ℤ) : ℝ) = 2 ^ 20 := by norm_num [P20]

theorem dist_eq56 (x m : Int) : dist x m = Gen5.dist x m := rfl

theorem leaf_ball6 (R : Rep6) (hR : repDataOK R = true) (v : Fin 6 → ℤ) (hv : v ≠ 0) (hs : ℕ → Fin 6 → ℤ)
    (hF : Gen5.Flag.IsFlag v hs) (h0 : hs 0 = LV R.h1 6) (h1 : hs 1 = LV R.h2 6)
    (N4 : Int) (P : Node3)
    (hP : node3DataOK R [(LM R.b 4 6 *ᵥ hs 2) 0, (LM R.b 4 6 *ᵥ hs 2) 1, (LM R.b 4 6 *ᵥ hs 2) 2,
      (LM R.b 4 6 *ᵥ hs 2) 3] N4 P = true) (L : Leaf)
    (hM : mOK (rows3 P.g) L.M [(LM P.b 3 6 *ᵥ hs 3) 0, (LM P.b 3 6 *ᵥ hs 3) 1, (LM P.b 3 6 *ᵥ hs 3) 2]
      (quad P.adj [(LM P.b 3 6 *ᵥ hs 3) 0, (LM P.b 3 6 *ᵥ hs 3) 1, (LM P.b 3 6 *ᵥ hs 3) 2]) = true)
    (hb : ballOK (leafData P.b P.D L).bp (leafData P.b P.D L).D (leafData P.b P.D L).wn L.ball = true)
    (hNL : ¬ ∃ t : ℝ, ∀ j, (1 : ℝ) / 6 ≤ Gen5.Flag.dZ ((v j : ℝ) * t))
    (s : Int) (hs1 : s = 1 ∨ s = -1) :
    4 * L.ball.r * L.ball.r *
      adjN2 (leafData P.b P.D L) (s * (LM (leafData P.b P.D L).bp 2 6 *ᵥ hs 4) 0)
        (s * (LM (leafData P.b P.D L).bp 2 6 *ᵥ hs 4) 1) < (leafData P.b P.D L).D * P60 := by
  obtain ⟨hspan, eD, hDpos, -, eN, -, hm4⟩ := leaf_setup6 R hR v hs hF h0 h1 N4 P hP L hM
  rw [adjN2_sgn _ _ _ _ hs1]
  -- leaf rows
  obtain ⟨hMl, -, -⟩ := mOK_parts _ _ _ _ hM
  simp only [List.length_cons, List.length_nil] at hMl
  obtain ⟨m0, m1, hLM⟩ := List.length_eq_two.1 (show L.M.length = 2 by omega)
  set d := leafData P.b P.D L
  set U := LM d.bp 2 6
  set A := adjN2 d ((U *ᵥ hs 4) 0) ((U *ᵥ hs 4) 1)
  have hDr : (0 : ℝ) < d.D := by exact_mod_cast hDpos
  have hmpos := Gen5.Flag.mm_pos v hs hF 4 (by norm_num)
  have hAr : (0 : ℝ) < A := by rw [hm4] at hmpos; exact (div_pos_iff_of_pos_right hDr).1 hmpos
  by_contra hcon
  push_neg at hcon
  apply hNL
  have hlen : d.bp.length = 2 := by simp [d, leafData, hLM]
  simp only [ballOK, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true, List.mem_range,
    forceI_eq] at hb
  obtain ⟨⟨⟨hr0, hlt⟩, _⟩, hj⟩ := hb
  rw [hlen] at hlt
  obtain ⟨t0, t1, ht⟩ := List.length_eq_two.1 hlt
  obtain ⟨u0, u1, hbp⟩ := List.length_eq_two.1 hlen
  set B : Matrix (Fin 2) (Fin 6) ℝ := U.map (Int.cast : ℤ → ℝ)
  set tv : Fin 2 → ℝ := ![(t0 : ℝ), t1]
  set x : Gen5.Flag.E 6 := (1 / 2 ^ 40 : ℝ) • Gen5.Flag.tl (Bᵀ *ᵥ tv)
  have hxo : x ∈ (Gen5.Flag.Lsp hs 4)ᗮ := by
    refine Submodule.smul_mem _ _ ?_
    rw [Gen5.Flag.tl_mulVec_transpose, ← hspan]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hcol : ∀ j : Fin 6, dot L.ball.t (col d.bp j) = t0 * U 0 j + t1 * U 1 j := by
    intro j; simp [ht, hbp, col, dot, U, LM]
  have hxj : ∀ j : Fin 6, x j = ((dot L.ball.t (col d.bp j) : ℤ) : ℝ) / 2 ^ 40 := by
    intro j
    rw [hcol]
    simp [x, Gen5.Flag.tl, B, tv, mulVec, dotProduct, Fin.sum_univ_two, transpose_apply]
    ring
  have hρ : (0 : ℝ) ≤ (L.ball.r : ℝ) / 2 ^ 30 := by
    have : (0 : ℝ) ≤ L.ball.r := by exact_mod_cast hr0
    positivity
  refine Gen5.Flag.alive_lonely v hv hs hF 4 (by norm_num) x (fun i hi => ⟨0, by
      rw [Int.cast_zero]
      exact Submodule.inner_right_of_mem_orthogonal (Gen5.Flag.mem_Lsp_of_lt hs hi) hxo⟩) _ _ hρ
    (fun j => ?_) ?_
  · obtain ⟨ha, hle⟩ := hj j j.2
    set a := 6 * dist (dot L.ball.t (col d.bp ↑j)) P40 - P40
    have hw : ‖(Gen5.Flag.Lsp hs 4)ᗮ.starProjection (EuclideanSpace.single j (1 : ℝ))‖ ^ 2 =
        (d.wn.getD j 0 : ℝ) / d.D := by
      have e : EuclideanSpace.single j (1 : ℝ) = Gen5.Flag.tl fun i => (((Pi.single j 1 : Fin 6 → ℤ) i : ℤ) : ℝ) := by
        ext i; simp [Gen5.Flag.tl, EuclideanSpace.single, Pi.single_apply]
      rw [e, Gen5.Flag.norm_proj_int U _ hspan (by rw [eD]; exact hDpos), eN, eD]
      congr 2
      have hj6 : (j : Nat) < 6 := j.2
      have hbp' : L.M.map (fun r => vecMat r P.b) = [u0, u1] := hbp
      simp [d, leafData, hbp', quad, matVec, dot, col, hbp, U, LM, mulVec_single_one, adjN2, hj6, List.range_succ]
      fin_cases j <;> simp <;> ring
    have hdz : Gen5.Flag.dZ (x j) - 1 / 6 = (a : ℝ) / (6 * 2 ^ 40) := by
      rw [hxj, show ((2 : ℝ) ^ 40) = ((2 ^ 40 : ℕ) : ℝ) by norm_num, Gen5.Flag.dZ_intdiv _ _ (by norm_num)]
      simp only [a, P40, dist_eq56]; push_cast; ring
    rw [hdz]
    have hapos : (0 : ℝ) < a := by exact_mod_cast ha
    have hle' : (L.ball.r : ℝ) * L.ball.r * 36 * 2 ^ 20 * d.wn.getD j 0 ≤ (a : ℝ) * a * d.D := by
      have := hle; rw [← P20_real6]; exact_mod_cast this
    apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (two_ne_zero)).1
    rw [mul_pow, hw]
    rw [div_pow, div_pow, mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  · rw [show Finset.Ico 4 (6 - 1) = {4} by decide, Finset.sum_singleton, hm4, div_pow]
    have hc : (d.D : ℝ) * 2 ^ 60 ≤ 4 * L.ball.r * L.ball.r * A := by
      rw [← P60_real6]; exact_mod_cast hcon
    rw [show (1 : ℝ) / (4 * (A / d.D)) = d.D / (4 * A) by field_simp,
      div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith

end Gen6

#print axioms Gen6.leaf_ball6
