import LRSpectrumFull.Sext6.Gen5.LeafR

/-!
# Gen5 lane B: the leaf ball clause of `keepI2` (Lemma 14.2 at depth 3)   (2026-12-10)

* `leaf_setup` — the leaf rows `U = M2 d.bp` span `(L₃)ᗮ`, `det(U Uᵀ) = d.D > 0`, and
  `(U y)ᵀ adj(U Uᵀ) (U y) = adjN2 d (U y)₀ (U y)₁`.
* `leaf_ball` — if `v ≠ 0` is not lonely, `4 r² adjN2 d (s x) (s y) < d.D 2⁶⁰` for the leaf ball (`ballOK`).
-/

namespace Gen5

open Matrix RealInnerProductSpace

theorem leaf_setup (R : Rep) (hR : repDataOK R = true) (v : Fin 5 → ℤ) (hs : ℕ → Fin 5 → ℤ)
    (hF : Flag.IsFlag v hs) (h0 : hs 0 = V5 R.h1) (h1 : hs 1 = V5 R.h2) (L : Leaf)
    (hM : mOK R L.M [(M3 R.b *ᵥ hs 2) 0, (M3 R.b *ᵥ hs 2) 1, (M3 R.b *ᵥ hs 2) 2]
      (quad R.adj [(M3 R.b *ᵥ hs 2) 0, (M3 R.b *ᵥ hs 2) 1, (M3 R.b *ᵥ hs 2) 2]) = true) :
    Submodule.span ℝ (Set.range fun i => Flag.tl (((M2 (leafData R L).bp).map (Int.cast : ℤ → ℝ)) i)) =
      (Flag.Lsp hs 3)ᗮ ∧
    (M2 (leafData R L).bp * (M2 (leafData R L).bp)ᵀ).det = (leafData R L).D ∧ 0 < (leafData R L).D ∧
    ∀ y : Fin 5 → ℤ, (M2 (leafData R L).bp *ᵥ y) ⬝ᵥ
      ((M2 (leafData R L).bp * (M2 (leafData R L).bp)ᵀ).adjugate *ᵥ (M2 (leafData R L).bp *ᵥ y)) =
      adjN2 (leafData R L) ((M2 (leafData R L).bp *ᵥ y) 0) ((M2 (leafData R L).bp *ᵥ y) 1) := by
  obtain ⟨hdet, hG, horth⟩ := child_rows R hR v hs hF h0 h1 L.M hM
  have hspan := Flag.rows_span v hs hF 2 (by norm_num) (d := 2) (by norm_num) _ hG horth
  obtain ⟨hD, -⟩ := leaf_facts R hR v hs hF h0 h1 L hM
  obtain ⟨m00, m01, m02, m10, m11, m12, hLM⟩ := mOK_shape R _ _ _ hM
  have hbp : (leafData R L).bp = [[m00, m01, m02], [m10, m11, m12]].map fun r => vecMat r R.b := by
    simp [leafData, hLM]
  have hm2 := mm2_rep R hR v hs hF h0 h1
  have hmpos := Flag.mm_pos v hs hF 2 (by norm_num)
  have hRD : 0 < R.D := by
    simp only [repDataOK, Bool.and_eq_true, decide_eq_true_eq] at hR; tauto
  have hNpos : 0 < adjN R ((M3 R.b *ᵥ hs 2) 0) ((M3 R.b *ᵥ hs 2) 1) ((M3 R.b *ᵥ hs 2) 2) := by
    rw [hm2] at hmpos
    have := (div_pos_iff_of_pos_right (by exact_mod_cast hRD : (0 : ℝ) < R.D)).1 hmpos
    exact_mod_cast this
  rw [hLM] at hdet hspan
  rw [hbp]
  have hGe := M2_gram R hR [m00, m01, m02] [m10, m11, m12]
  refine ⟨hspan, by rw [hdet, hD], by rw [hD]; exact hNpos, fun y => ?_⟩
  rw [adjugate_fin_two]
  simp only [dotProduct, mulVec, Fin.sum_univ_two, of_apply, cons_val', cons_val_zero, cons_val_one,
    empty_val', cons_val_fin_one, head_cons]
  rw [hGe 0 0, hGe 0 1, hGe 1 0, hGe 1 1]
  simp [leafData, hLM, adjN2, dot_comm (vecMat [m10, m11, m12] R.b) (vecMat [m00, m01, m02] R.b)]
  ring

theorem leaf_ball (R : Rep) (hR : repDataOK R = true) (v : Fin 5 → ℤ) (hv : v ≠ 0) (hs : ℕ → Fin 5 → ℤ)
    (hF : Flag.IsFlag v hs) (h0 : hs 0 = V5 R.h1) (h1 : hs 1 = V5 R.h2) (L : Leaf)
    (hM : mOK R L.M [(M3 R.b *ᵥ hs 2) 0, (M3 R.b *ᵥ hs 2) 1, (M3 R.b *ᵥ hs 2) 2]
      (quad R.adj [(M3 R.b *ᵥ hs 2) 0, (M3 R.b *ᵥ hs 2) 1, (M3 R.b *ᵥ hs 2) 2]) = true)
    (hb : ballOK (leafData R L).bp (leafData R L).D (leafData R L).wn L.ball = true)
    (hNL : ¬ ∃ t : ℝ, ∀ j, (1 : ℝ) / 5 ≤ Flag.dZ ((v j : ℝ) * t))
    (s : Int) (hs1 : s = 1 ∨ s = -1) :
    4 * L.ball.r * L.ball.r *
      adjN2 (leafData R L) (s * (M2 (leafData R L).bp *ᵥ hs 3) 0) (s * (M2 (leafData R L).bp *ᵥ hs 3) 1) <
      (leafData R L).D * P60 := by
  obtain ⟨hspan, eD, hDpos, eN⟩ := leaf_setup R hR v hs hF h0 h1 L hM
  obtain ⟨-, hm3⟩ := leaf_facts R hR v hs hF h0 h1 L hM
  have hsgn : adjN2 (leafData R L) (s * (M2 (leafData R L).bp *ᵥ hs 3) 0) (s * (M2 (leafData R L).bp *ᵥ hs 3) 1) =
      adjN2 (leafData R L) ((M2 (leafData R L).bp *ᵥ hs 3) 0) ((M2 (leafData R L).bp *ᵥ hs 3) 1) := by
    rcases hs1 with rfl | rfl
    · simp
    · simp only [neg_one_mul]; exact adjN2_neg _ _ _
  rw [hsgn]
  set d := leafData R L
  set U := M2 d.bp
  set A := adjN2 d ((U *ᵥ hs 3) 0) ((U *ᵥ hs 3) 1)
  have hDr : (0 : ℝ) < d.D := by exact_mod_cast hDpos
  have hmpos := Flag.mm_pos v hs hF 3 (by norm_num)
  have hAr : (0 : ℝ) < A := by rw [hm3] at hmpos; exact (div_pos_iff_of_pos_right hDr).1 hmpos
  by_contra hcon
  push_neg at hcon
  apply hNL
  -- the ball point
  have hlen : d.bp.length = 2 := by
    obtain ⟨m00, m01, m02, m10, m11, m12, hLM⟩ := mOK_shape R _ _ _ hM
    simp [d, leafData, hLM]
  simp only [ballOK, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true, List.mem_range,
    forceI_eq] at hb
  obtain ⟨⟨⟨hr0, hlt⟩, _⟩, hj⟩ := hb
  rw [hlen] at hlt
  obtain ⟨t0, t1, ht⟩ := List.length_eq_two.1 hlt
  obtain ⟨u0, u1, hbp⟩ := List.length_eq_two.1 hlen
  set B : Matrix (Fin 2) (Fin 5) ℝ := U.map (Int.cast : ℤ → ℝ)
  set tv : Fin 2 → ℝ := ![(t0 : ℝ), t1]
  set x : Flag.E 5 := (1 / 2 ^ 40 : ℝ) • Flag.tl (Bᵀ *ᵥ tv)
  have hxo : x ∈ (Flag.Lsp hs 3)ᗮ := by
    refine Submodule.smul_mem _ _ ?_
    rw [Flag.tl_mulVec_transpose, ← hspan]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hcol : ∀ j : Fin 5, dot L.ball.t (col d.bp j) = t0 * U 0 j + t1 * U 1 j := by
    intro j; simp [ht, hbp, col, dot, U, M2]
  have hxj : ∀ j : Fin 5, x j = ((dot L.ball.t (col d.bp j) : ℤ) : ℝ) / 2 ^ 40 := by
    intro j
    rw [hcol]
    simp [x, Flag.tl, B, tv, mulVec, dotProduct, Fin.sum_univ_two, transpose_apply]
    ring
  have hρ : (0 : ℝ) ≤ (L.ball.r : ℝ) / 2 ^ 30 := by
    have : (0 : ℝ) ≤ L.ball.r := by exact_mod_cast hr0
    positivity
  refine Flag.alive_lonely v hv hs hF 3 (by norm_num) x (fun i hi => ⟨0, by
      rw [Int.cast_zero]
      exact Submodule.inner_right_of_mem_orthogonal (Flag.mem_Lsp_of_lt hs hi) hxo⟩) _ _ hρ
    (fun j => ?_) ?_
  · obtain ⟨ha, hle⟩ := hj j j.2
    set a := 5 * dist (dot L.ball.t (col d.bp ↑j)) P40 - P40
    have hw : ‖(Flag.Lsp hs 3)ᗮ.starProjection (EuclideanSpace.single j (1 : ℝ))‖ ^ 2 =
        (d.wn.getD j 0 : ℝ) / d.D := by
      have e : EuclideanSpace.single j (1 : ℝ) = Flag.tl fun i => (((Pi.single j 1 : Fin 5 → ℤ) i : ℤ) : ℝ) := by
        ext i; simp [Flag.tl, EuclideanSpace.single, Pi.single_apply]
      rw [e, Flag.norm_proj_int U _ hspan (by rw [eD]; exact hDpos), eN, eD]
      congr 2
      have hj5 : (j : Nat) < 5 := j.2
      have hbp' : L.M.map (fun r => vecMat r R.b) = [u0, u1] := hbp
      simp [d, leafData, hbp', quad, matVec, dot, col, hbp, U, M2, mulVec_single_one, adjN2, hj5, List.range_succ]
      fin_cases j <;> simp <;> ring
    have hdz : Flag.dZ (x j) - 1 / 5 = (a : ℝ) / (5 * 2 ^ 40) := by
      rw [hxj, show ((2 : ℝ) ^ 40) = ((2 ^ 40 : ℕ) : ℝ) by norm_num, Flag.dZ_intdiv _ _ (by norm_num)]
      simp only [a, P40]; push_cast; ring
    rw [hdz]
    have hapos : (0 : ℝ) < a := by exact_mod_cast ha
    have hle' : (L.ball.r : ℝ) * L.ball.r * 25 * 2 ^ 20 * d.wn.getD j 0 ≤ (a : ℝ) * a * d.D := by
      have := hle; rw [← P20_real]; exact_mod_cast this
    apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (two_ne_zero)).1
    rw [mul_pow, hw]
    rw [div_pow, div_pow, mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  · rw [show Finset.Ico 3 (5 - 1) = {3} by decide, Finset.sum_singleton, hm3, div_pow]
    have hc : (d.D : ℝ) * 2 ^ 60 ≤ 4 * L.ball.r * L.ball.r * A := by
      rw [← P60_real]; exact_mod_cast hcon
    rw [show (1 : ℝ) / (4 * (A / d.D)) = d.D / (4 * A) by field_simp,
      div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith

end Gen5

#print axioms Gen5.leaf_setup
#print axioms Gen5.leaf_ball
