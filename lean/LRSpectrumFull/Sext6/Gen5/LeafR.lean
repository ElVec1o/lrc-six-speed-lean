import LRSpectrumFull.Sext6.Gen5.LeafLine

/-!
# Gen5 lane B: leaf quantities `m₄ = N'/D'`, `D' = N`, and the (R) clause of `keepI2`   (2026-12-10)

For a leaf `L` of a certified rep (`mOK R L.M c (quad adj c)`, `c` the class of `h₃`), with `d = leafData R L`:
* `leaf_D` — `d.D = N = adjN R c` (so `d.D > 0`, and `d.Dm = R.D` by definition);
* `leaf_mm` — `m₄ = adjN2 d x y / d.D` with `(x, y) = bp h₄`;
* `leaf_R` — (R): `3 d.D² ≤ 4 d.Dm · adjN2 d (s x) (s y)` for `s = ±1`.
-/

namespace Gen5

open Matrix RealInnerProductSpace

theorem vecMat_length (R : Rep) (hR : repDataOK R = true) (r : List Int) : (vecMat r R.b).length = 5 := by
  obtain ⟨r0, r1, r2, hb, l0, -⟩ := rep_gram R hR
  simp [vecMat, hb, l0]

theorem M2_gram (R : Rep) (hR : repDataOK R = true) (u w : List Int) (i i' : Fin 2) :
    (M2 ([u, w].map fun r => vecMat r R.b) * (M2 ([u, w].map fun r => vecMat r R.b))ᵀ) i i' =
      dot (([u, w].map fun r => vecMat r R.b).getD i []) (([u, w].map fun r => vecMat r R.b).getD i' []) := by
  have hl : (([u, w].map fun r => vecMat r R.b).getD i' []).length = 5 := by
    fin_cases i' <;> simp [vecMat_length R hR]
  rw [dot_V5 _ _ hl, mul_apply]; rfl

theorem adjN2_neg (d : LD) (x y : Int) : adjN2 d (-x) (-y) = adjN2 d x y := by
  simp only [adjN2]; ring

theorem leaf_facts (R : Rep) (hR : repDataOK R = true) (v : Fin 5 → ℤ) (hs : ℕ → Fin 5 → ℤ)
    (hF : Flag.IsFlag v hs) (h0 : hs 0 = V5 R.h1) (h1 : hs 1 = V5 R.h2) (L : Leaf)
    (hM : mOK R L.M [(M3 R.b *ᵥ hs 2) 0, (M3 R.b *ᵥ hs 2) 1, (M3 R.b *ᵥ hs 2) 2]
      (quad R.adj [(M3 R.b *ᵥ hs 2) 0, (M3 R.b *ᵥ hs 2) 1, (M3 R.b *ᵥ hs 2) 2]) = true) :
    (leafData R L).D = adjN R ((M3 R.b *ᵥ hs 2) 0) ((M3 R.b *ᵥ hs 2) 1) ((M3 R.b *ᵥ hs 2) 2) ∧
    Flag.mm hs 3 = (adjN2 (leafData R L) ((M2 (leafData R L).bp *ᵥ hs 3) 0)
      ((M2 (leafData R L).bp *ᵥ hs 3) 1) : ℝ) / (leafData R L).D := by
  obtain ⟨hdet, hG, horth⟩ := child_rows R hR v hs hF h0 h1 L.M hM
  have hspan := Flag.rows_span v hs hF 2 (by norm_num) (d := 2) (by norm_num) _ hG horth
  obtain ⟨m00, m01, m02, m10, m11, m12, hLM⟩ := mOK_shape R _ _ _ hM
  have hbp : (leafData R L).bp = [[m00, m01, m02], [m10, m11, m12]].map fun r => vecMat r R.b := by
    simp [leafData, hLM]
  rw [hLM] at hdet hspan
  set U := M2 ([[m00, m01, m02], [m10, m11, m12]].map fun r => vecMat r R.b)
  have hGe := M2_gram R hR [m00, m01, m02] [m10, m11, m12]
  -- `D' = det (U Uᵀ)`
  have hD' : (leafData R L).D = (U * Uᵀ).det := by
    rw [det_fin_two, hGe, hGe, hGe, hGe]
    simp only [leafData, hLM]
    simp [dot_comm (vecMat [m10, m11, m12] R.b) (vecMat [m00, m01, m02] R.b)]
  have hm2 := mm2_rep R hR v hs hF h0 h1
  have hmpos := Flag.mm_pos v hs hF 2 (by norm_num)
  have hRD : 0 < R.D := by
    simp only [repDataOK, Bool.and_eq_true, decide_eq_true_eq] at hR; tauto
  have hNpos : 0 < adjN R ((M3 R.b *ᵥ hs 2) 0) ((M3 R.b *ᵥ hs 2) 1) ((M3 R.b *ᵥ hs 2) 2) := by
    rw [hm2] at hmpos
    have := (div_pos_iff_of_pos_right (by exact_mod_cast hRD : (0 : ℝ) < R.D)).1 hmpos
    exact_mod_cast this
  have key : (U *ᵥ hs 3) ⬝ᵥ ((U * Uᵀ).adjugate *ᵥ (U *ᵥ hs 3)) =
      adjN2 (leafData R L) ((U *ᵥ hs 3) 0) ((U *ᵥ hs 3) 1) := by
    rw [adjugate_fin_two]
    simp only [dotProduct, mulVec, Fin.sum_univ_two, of_apply, cons_val', cons_val_zero, cons_val_one,
      empty_val', cons_val_fin_one, head_cons]
    rw [hGe 0 0, hGe 0 1, hGe 1 0, hGe 1 1]
    simp [leafData, hLM, adjN2, dot_comm (vecMat [m10, m11, m12] R.b) (vecMat [m00, m01, m02] R.b)]
    ring
  refine ⟨hD'.trans hdet, ?_⟩
  rw [Flag.mm, Flag.proj, Flag.emb_eq, Flag.norm_proj_int U _ hspan (by rw [hdet]; exact hNpos), ← hD', hbp, key]

/-- **(R) at the leaf.** -/
theorem leaf_R (R : Rep) (hR : repDataOK R = true) (v : Fin 5 → ℤ) (hs : ℕ → Fin 5 → ℤ)
    (hF : Flag.IsFlag v hs) (h0 : hs 0 = V5 R.h1) (h1 : hs 1 = V5 R.h2) (L : Leaf)
    (hM : mOK R L.M [(M3 R.b *ᵥ hs 2) 0, (M3 R.b *ᵥ hs 2) 1, (M3 R.b *ᵥ hs 2) 2]
      (quad R.adj [(M3 R.b *ᵥ hs 2) 0, (M3 R.b *ᵥ hs 2) 1, (M3 R.b *ᵥ hs 2) 2]) = true)
    (s : Int) (hs1 : s = 1 ∨ s = -1) :
    3 * (leafData R L).D * (leafData R L).D ≤ 4 * (leafData R L).Dm *
      adjN2 (leafData R L) (s * (M2 (leafData R L).bp *ᵥ hs 3) 0) (s * (M2 (leafData R L).bp *ᵥ hs 3) 1) := by
  obtain ⟨hD, hm3⟩ := leaf_facts R hR v hs hF h0 h1 L hM
  have hsgn : adjN2 (leafData R L) (s * (M2 (leafData R L).bp *ᵥ hs 3) 0) (s * (M2 (leafData R L).bp *ᵥ hs 3) 1) =
      adjN2 (leafData R L) ((M2 (leafData R L).bp *ᵥ hs 3) 0) ((M2 (leafData R L).bp *ᵥ hs 3) 1) := by
    rcases hs1 with rfl | rfl
    · simp
    · simp only [neg_one_mul]; exact adjN2_neg _ _ _
  rw [hsgn]
  have hm2 := mm2_rep R hR v hs hF h0 h1
  have hkz := Flag.kz_step v hs hF 2 (by norm_num)
  rw [show (2 : ℕ) + 1 = 3 from rfl, hm3, hm2, hD] at hkz
  have hRD : 0 < R.D := by
    simp only [repDataOK, Bool.and_eq_true, decide_eq_true_eq] at hR; tauto
  have hmpos := Flag.mm_pos v hs hF 2 (by norm_num)
  rw [hm2] at hmpos
  have hN : (0 : ℝ) < adjN R ((M3 R.b *ᵥ hs 2) 0) ((M3 R.b *ᵥ hs 2) 1) ((M3 R.b *ᵥ hs 2) 2) :=
    (div_pos_iff_of_pos_right (by exact_mod_cast hRD : (0 : ℝ) < R.D)).1 hmpos
  have hRDr : (0 : ℝ) < R.D := by exact_mod_cast hRD
  rw [hD, show (leafData R L).Dm = R.D from rfl]
  rw [show (3 : ℝ) / 4 * ((adjN R ((M3 R.b *ᵥ hs 2) 0) ((M3 R.b *ᵥ hs 2) 1) ((M3 R.b *ᵥ hs 2) 2) : ℝ) / R.D) =
    (3 * adjN R ((M3 R.b *ᵥ hs 2) 0) ((M3 R.b *ᵥ hs 2) 1) ((M3 R.b *ᵥ hs 2) 2)) / (4 * R.D) by ring,
    div_le_div_iff₀ (by positivity) hN] at hkz
  have : ((3 * adjN R ((M3 R.b *ᵥ hs 2) 0) ((M3 R.b *ᵥ hs 2) 1) ((M3 R.b *ᵥ hs 2) 2) *
      adjN R ((M3 R.b *ᵥ hs 2) 0) ((M3 R.b *ᵥ hs 2) 1) ((M3 R.b *ᵥ hs 2) 2) : ℤ) : ℝ) ≤
      ((4 * R.D * adjN2 (leafData R L) ((M2 (leafData R L).bp *ᵥ hs 3) 0) ((M2 (leafData R L).bp *ᵥ hs 3) 1) : ℤ) : ℝ) := by
    push_cast; nlinarith
  exact_mod_cast this

end Gen5

#print axioms Gen5.leaf_facts
#print axioms Gen5.leaf_R
