import LRSpectrumFull.Sext6.Gen6.LaneB.CritPlane6

/-!
# Lane B, n = 6, step 2: node children in matrix form, and the generic row lemma   (2026-12-10)

`node_child6`: the data glue of `crit_plane6`, exported (child rows `= Mc · P.b`, all `plane_gen` hypotheses).
`rows_gen`: the rows `Mc Bz` have unit Gram determinant and are `⊥ hs₀ … hs_{k+1}` (input of `vec_in_rows`,
`vec_on_line`).
-/

namespace Gen6

open Matrix

theorem node_child6 (R : Rep6) (hR : repDataOK R = true) (v : Fin 6 → ℤ) (hs : ℕ → Fin 6 → ℤ)
    (hF : Gen5.Flag.IsFlag v hs) (h0 : hs 0 = LV R.h1 6) (h1 : hs 1 = LV R.h2 6)
    (N4 : Int) (P : Node3)
    (hP : node3DataOK R [(LM R.b 4 6 *ᵥ hs 2) 0, (LM R.b 4 6 *ᵥ hs 2) 1, (LM R.b 4 6 *ᵥ hs 2) 2,
      (LM R.b 4 6 *ᵥ hs 2) 3] N4 P = true)
    (M : List (List Int))
    (hM : mOK (rows3 P.g) M [(LM P.b 3 6 *ᵥ hs 3) 0, (LM P.b 3 6 *ᵥ hs 3) 1, (LM P.b 3 6 *ᵥ hs 3) 2]
      (quad P.adj [(LM P.b 3 6 *ᵥ hs 3) 0, (LM P.b 3 6 *ᵥ hs 3) 1, (LM P.b 3 6 *ᵥ hs 3) 2]) = true) :
    ∃ Mc : Matrix (Fin 2) (Fin 3) ℤ, LM (M.map fun r => vecMat r P.b) 2 6 = Mc * LM P.b 3 6 ∧
      (∀ j, j < 2 + 1 → LM P.b 3 6 *ᵥ hs j = 0) ∧ 0 < (LM P.b 3 6 * (LM P.b 3 6)ᵀ).det ∧
      Mc *ᵥ (LM P.b 3 6 *ᵥ hs 3) = 0 ∧
      (Mc * (LM P.b 3 6 * (LM P.b 3 6)ᵀ) * Mcᵀ).det =
        (LM P.b 3 6 *ᵥ hs 3) ⬝ᵥ ((LM P.b 3 6 * (LM P.b 3 6)ᵀ).adjugate *ᵥ (LM P.b 3 6 *ᵥ hs 3)) := by
  -- rep data
  have hR' := hR
  simp only [repDataOK, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true] at hR'
  have lh1 : R.h1.length = 6 := by tauto
  have lh2 : R.h2.length = 6 := by tauto
  have lb : R.b.length = 4 := by tauto
  have lbr : ∀ r ∈ R.b, r.length = 6 := by tauto
  have hort : ∀ r ∈ R.b, dot r R.h1 = 0 ∧ dot r R.h2 = 0 := by
    intro r hr; have := hR'.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 r hr; simpa using this
  -- node data
  have hP' := hP
  simp only [node3DataOK, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true] at hP'
  have hPM : mOK R.g P.M [(LM R.b 4 6 *ᵥ hs 2) 0, (LM R.b 4 6 *ᵥ hs 2) 1, (LM R.b 4 6 *ᵥ hs 2) 2,
      (LM R.b 4 6 *ᵥ hs 2) 3] N4 = true := by tauto
  have hPb : P.b = P.M.map (fun r => vecMat r R.b) := by tauto
  have hPg : P.g = flat (gram P.b) := by tauto
  have hPadj : P.adj = adj3 P.g := by tauto
  have hPD : P.D = det3 P.g := by tauto
  have hPD0 : 0 < P.D := by tauto
  obtain ⟨hPMl, hPMr, -⟩ := mOK_parts _ _ _ _ hPM
  simp only [List.length_cons, List.length_nil] at hPMl hPMr
  -- matrices
  have hBz : LM P.b 3 6 = LM P.M 3 4 * LM R.b 4 6 := by
    rw [hPb]; exact LM_map_vecMat _ _ 3 4 6 (by norm_num) (fun r hr => (hPMr r hr).1) lb lbr
  have hB0 : LM R.b 4 6 *ᵥ hs 0 = 0 := by
    rw [h0]; exact LM_mulVec_zero _ _ 4 6 lb (fun r hr => ⟨lbr r hr, (hort r hr).1⟩) lh1
  have hB1 : LM R.b 4 6 *ᵥ hs 1 = 0 := by
    rw [h1]; exact LM_mulVec_zero _ _ 4 6 lb (fun r hr => ⟨lbr r hr, (hort r hr).2⟩) lh2
  have hB2 : LM P.M 3 4 *ᵥ (LM R.b 4 6 *ᵥ hs 2) = 0 := by
    have := LM_mulVec_zero P.M _ 3 4 (by omega) (fun r hr => hPMr r hr) (by simp)
    convert this using 2
    funext i; fin_cases i <;> rfl
  have hBort : ∀ j, j < 2 + 1 → LM P.b 3 6 *ᵥ hs j = 0 := by
    intro j hj
    rw [hBz, ← mulVec_mulVec]
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl
    · rw [hB0, mulVec_zero]
    · rw [hB1, mulVec_zero]
    · exact hB2
  -- shapes of P.b
  have lPb : P.b.length = 3 := by rw [hPb, List.length_map]; omega
  have lPbr : ∀ r ∈ P.b, r.length = 6 := by
    intro r hr; rw [hPb, List.mem_map] at hr; obtain ⟨x, -, rfl⟩ := hr
    apply vecMat_length
    cases hb : R.b with
    | nil => rw [hb] at lb; simp at lb
    | cons y ys => exact lbr y (by simp [hb])
  obtain ⟨b0, b1, b2, hb3⟩ := List.length_eq_three.1 lPb
  have l0 := lPbr b0 (by simp [hb3])
  have l1 := lPbr b1 (by simp [hb3])
  have l2 := lPbr b2 (by simp [hb3])
  have hG := LM3_eq b0 b1 b2 l0 l1 l2
  rw [← hb3] at hG
  have hgl : P.g = [dot b0 b0, dot b0 b1, dot b0 b2, dot b1 b0, dot b1 b1, dot b1 b2, dot b2 b0, dot b2 b1,
      dot b2 b2] := by rw [hPg, hb3]; simp [gram, flat]
  have hD : 0 < (LM P.b 3 6 * (LM P.b 3 6)ᵀ).det := by
    rw [hG, det_fin_three]; rw [hPD, hgl] at hPD0; simp [det3] at hPD0 ⊢; linarith
  -- child rows
  obtain ⟨hMl, hMr, hMd⟩ := mOK_parts _ _ _ _ hM
  simp only [List.length_cons, List.length_nil] at hMl hMr
  have hMc : LM M 2 3 *ᵥ (LM P.b 3 6 *ᵥ hs 3) = 0 := by
    have := LM_mulVec_zero M _ 2 3 (by omega) (fun r hr => hMr r hr) (by simp)
    convert this using 2
    funext i; fin_cases i <;> rfl
  obtain ⟨u, w, hMuw⟩ := List.length_eq_two.1 (show M.length = 2 by omega)
  obtain ⟨u0, u1, u2, rfl⟩ := len3 u (by have := (hMr u (by simp [hMuw])).1; simpa using this)
  obtain ⟨w0, w1, w2, rfl⟩ := len3 w (by have := (hMr w (by simp [hMuw])).1; simpa using this)
  subst hMuw
  have hMdet : (LM [[u0, u1, u2], [w0, w1, w2]] 2 3 * (LM P.b 3 6 * (LM P.b 3 6)ᵀ) *
      (LM [[u0, u1, u2], [w0, w1, w2]] 2 3)ᵀ).det =
      (LM P.b 3 6 *ᵥ hs 3) ⬝ᵥ ((LM P.b 3 6 * (LM P.b 3 6)ᵀ).adjugate *ᵥ (LM P.b 3 6 *ᵥ hs 3)) := by
    have e1 := hMd
    generalize LM P.b 3 6 *ᵥ hs 3 = z at e1 ⊢
    rw [hPadj, hgl] at e1
    rw [hG, adjugate_fin_three, det_fin_two]
    simp only [rows3, hgl] at e1
    simp [detL, dot, matVec, quad, adj3, List.range_succ, List.eraseIdx] at e1
    simp [LM, mul_apply, Fin.sum_univ_three, mulVec, dotProduct, transpose_apply]
    linear_combination e1
  exact ⟨_, LM_map_vecMat _ _ 2 3 6 (by norm_num) (by simp) lPb lPbr, hBort, hD, hMc, hMdet⟩

/-- generic: rows `U = Mc Bz` satisfy the hypotheses of `vec_in_rows` / `vec_on_line` -/
theorem rows_gen {n : ℕ} (v : Fin n → ℤ) (hs : ℕ → Fin n → ℤ) (hF : Gen5.Flag.IsFlag v hs) (k d : ℕ)
    (hk : k + 2 ≤ n - 1) (hdn : d + 1 + (k + 1) = n) (Bz : Matrix (Fin (d + 1)) (Fin n) ℤ)
    (hBort : ∀ j, j < k + 1 → Bz *ᵥ hs j = 0) (hD : 0 < (Bz * Bzᵀ).det)
    (Mc : Matrix (Fin d) (Fin (d + 1)) ℤ) (hMc : Mc *ᵥ (Bz *ᵥ hs (k + 1)) = 0)
    (hMdet : (Mc * (Bz * Bzᵀ) * Mcᵀ).det =
      (Bz *ᵥ hs (k + 1)) ⬝ᵥ ((Bz * Bzᵀ).adjugate *ᵥ (Bz *ᵥ hs (k + 1)))) :
    IsUnit (((Mc * Bz).map (Int.cast : ℤ → ℝ)) * ((Mc * Bz).map (Int.cast : ℤ → ℝ))ᵀ).det ∧
    ∀ i, ∀ j, j < k + 1 + 1 → inner ℝ (Gen5.Flag.tl (((Mc * Bz).map (Int.cast : ℤ → ℝ)) i)) (Gen5.Flag.emb (hs j)) = 0 := by
  open Gen5.Flag in
  have hGB : IsUnit ((Bz.map (Int.cast : ℤ → ℝ)) * (Bz.map (Int.cast : ℤ → ℝ))ᵀ).det := by
    rw [det_cast]; exact isUnit_iff_ne_zero.2 (by exact_mod_cast hD.ne')
  have hspan := Gen5.Flag.rows_span v hs hF k (by omega) hdn _ hGB (fun i j hj => by
    rw [Gen5.Flag.inner_rows, hBort j hj]; simp)
  have hmm : Gen5.Flag.mm hs (k + 1) = (((Bz *ᵥ hs (k + 1)) ⬝ᵥ ((Bz * Bzᵀ).adjugate *ᵥ (Bz *ᵥ hs (k + 1))) : ℤ) : ℝ) /
      ((Bz * Bzᵀ).det : ℝ) := by
    rw [Gen5.Flag.mm, Gen5.Flag.proj, Gen5.Flag.emb_eq, Gen5.Flag.norm_proj_int Bz _ hspan hD]
  have hpos := Gen5.Flag.mm_pos v hs hF (k + 1) (by omega)
  rw [hmm] at hpos
  have hN : 0 < (Bz *ᵥ hs (k + 1)) ⬝ᵥ ((Bz * Bzᵀ).adjugate *ᵥ (Bz *ᵥ hs (k + 1))) := by
    have hDr : (0 : ℝ) < (Bz * Bzᵀ).det := by exact_mod_cast hD
    exact_mod_cast (div_pos_iff_of_pos_right hDr).1 hpos
  have hUU : (Mc * Bz) * (Mc * Bz)ᵀ = Mc * (Bz * Bzᵀ) * Mcᵀ := by
    simp only [transpose_mul, Matrix.mul_assoc]
  refine ⟨?_, fun i j hj => ?_⟩
  · rw [Gen5.Flag.det_cast, hUU, hMdet]; exact isUnit_iff_ne_zero.2 (by exact_mod_cast hN.ne')
  · rw [Gen5.Flag.inner_rows]
    have : (Mc * Bz) *ᵥ hs j = 0 := by
      rw [← mulVec_mulVec]
      rcases Nat.lt_or_ge j (k + 1) with h | h
      · rw [hBort j h, mulVec_zero]
      · obtain rfl : j = k + 1 := by omega
        exact hMc
    rw [this]; simp

end Gen6

#print axioms Gen6.node_child6
#print axioms Gen6.rows_gen
