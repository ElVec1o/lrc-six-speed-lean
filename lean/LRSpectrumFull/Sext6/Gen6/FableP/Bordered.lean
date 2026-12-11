import LRSpectrumFull.Sext6.Gen6.FableP.Level2
import LRSpectrumFull.Sext6.Gen5.TopSound
import LRSpectrumFull.Sext6.Gen6.LaneB.ListMatB

/-!
# Lane B (2026-12-10): bordered determinant `bordered_detL`

`detL (d+1) (gram (b ++ [e])) = D (e·e) − βᵀ adj(B Bᵀ) β` with `B = LM b d n`, `β = B e`, `D = det(B Bᵀ) ≠ 0`.
(Schur complement over `ℚ`, then list ↔ matrix.)
-/

namespace Gen6

open Matrix

theorem detL_eq56 : ∀ (m : ℕ) (rows : List (List Int)), detL m rows = Gen5.Top.detL m rows
  | 0, _ => by simp [detL, Gen5.Top.detL]
  | m + 1, rows => by
    rw [detL, Gen5.Top.detL]
    congr 1
    refine List.map_congr_left fun j _ => ?_
    rw [detL_eq56 m]

/-- Schur complement for a bordered integer matrix. -/
theorem bordered_det {d : ℕ} (G : Matrix (Fin d) (Fin d) ℤ) (hG : G.det ≠ 0) (β : Fin d → ℤ) (c : ℤ) :
    (fromBlocks G (replicateCol (Fin 1) β) (replicateRow (Fin 1) β) (of fun _ _ => c)).det =
      G.det * c - β ⬝ᵥ (G.adjugate *ᵥ β) := by
  have hinj : Function.Injective (Int.cast : ℤ → ℚ) := Int.cast_injective
  apply hinj
  set f := Int.castRingHom ℚ
  have h1 : ((fromBlocks G (replicateCol (Fin 1) β) (replicateRow (Fin 1) β) (of fun _ _ => c)).det : ℚ) =
      (fromBlocks (f.mapMatrix G) (replicateCol (Fin 1) (fun i => (β i : ℚ)))
        (replicateRow (Fin 1) (fun i => (β i : ℚ))) (of fun _ _ => (c : ℚ))).det := by
    rw [show ((fromBlocks G (replicateCol (Fin 1) β) (replicateRow (Fin 1) β) (of fun _ _ => c)).det : ℚ) =
      f (fromBlocks G (replicateCol (Fin 1) β) (replicateRow (Fin 1) β) (of fun _ _ => c)).det from rfl,
      RingHom.map_det]
    congr 1
    ext i j; rcases i with i | i <;> rcases j with j | j <;> simp [f]
  have hGq : IsUnit (f.mapMatrix G).det := by
    rw [← RingHom.map_det]; exact isUnit_iff_ne_zero.2 (by simpa [f] using hG)
  letI := (f.mapMatrix G).invertibleOfIsUnitDet hGq
  have hu : ∀ M : Matrix (Fin 1) (Fin 1) ℚ, M.det = M 0 0 := fun M => Matrix.det_unique M
  rw [h1, det_fromBlocks₁₁, hu]
  rw [invOf_eq_nonsing_inv, inv_def, Ring.inverse_eq_inv']
  have hadj : (f.mapMatrix G).adjugate = f.mapMatrix G.adjugate := (RingHom.map_adjugate f G).symm
  have hdet : (f.mapMatrix G).det = (G.det : ℚ) := by rw [← RingHom.map_det]; rfl
  rw [hadj, hdet]
  have hD0 : (G.det : ℚ) ≠ 0 := by exact_mod_cast hG
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc, ← replicateCol_mulVec,
    replicateRow_mul_replicateCol, sub_apply, smul_apply, of_apply, of_apply, smul_eq_mul]
  have e : (fun i => ((β i : ℤ) : ℚ)) ⬝ᵥ (f.mapMatrix G.adjugate *ᵥ fun i => ((β i : ℤ) : ℚ)) =
      ((β ⬝ᵥ (G.adjugate *ᵥ β) : ℤ) : ℚ) := by
    simp [dotProduct, mulVec, f]
  rw [e]
  field_simp
  push_cast
  ring

theorem gram_getD (L : List (List Int)) (i j : ℕ) (hi : i < L.length) (hj : j < L.length) :
    ((gram L).getD i []).getD j 0 = dot (L.getD i []) (L.getD j []) := by
  simp [gram, List.getD_eq_getElem?_getD, hi, hj]

/-- **bordered_detL** -/
theorem bordered_detL (b : List (List Int)) (e : List Int) (d n : ℕ) (hb : b.length = d)
    (hr : ∀ r ∈ b, r.length = n) (he : e.length = n)
    (hG : (LM b d n * (LM b d n)ᵀ).det ≠ 0) :
    detL (d + 1) (gram (b ++ [e])) = (LM b d n * (LM b d n)ᵀ).det * (LV e n ⬝ᵥ LV e n) -
      (LM b d n *ᵥ LV e n) ⬝ᵥ ((LM b d n * (LM b d n)ᵀ).adjugate *ᵥ (LM b d n *ᵥ LV e n)) := by
  set L := b ++ [e]
  have hL : L.length = d + 1 := by simp [L, hb]
  have hLr : ∀ r ∈ L, r.length = n := by
    intro r hr'; simp only [L, List.mem_append, List.mem_singleton] at hr'
    rcases hr' with h | rfl; exact hr r h; exact he
  have hgl : (gram L).length = d + 1 := by simp [gram, hL]
  have hgr : ∀ r ∈ gram L, r.length = d + 1 := by
    intro r hr'; simp only [gram, List.mem_map] at hr'; obtain ⟨x, -, rfl⟩ := hr'; simp [hL]
  rw [detL_eq56, Gen5.Top.detL_eq _ _ hgl hgr, ← bordered_det _ hG]
  rw [← det_submatrix_equiv_self finSumFinEquiv.symm]
  congr 1
  have hLi : ∀ i : Fin d, L.getD i [] = b.getD i [] := by
    intro i; simp [L, List.getD_eq_getElem?_getD, List.getElem?_append_left (show (i : ℕ) < b.length by omega)]
  have hLd : L.getD d [] = e := by
    simp [L, List.getD_eq_getElem?_getD, List.getElem?_append_right (show b.length ≤ d by omega), hb]
  have hbi : ∀ i : Fin d, (b.getD i []).length = n := by
    intro i; apply hr; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; exact List.getElem_mem _
  ext i j
  simp only [submatrix_apply]
  refine Fin.lastCases ?_ (fun a => ?_) i <;> refine Fin.lastCases ?_ (fun c => ?_) j
  · simp only [Gen5.LM.toM, finSumFinEquiv_symm_last, fromBlocks_apply₂₂, of_apply, Fin.val_last]
    rw [gram_getD L d d (by omega) (by omega), hLd, dot_sum _ _ n he he]
    simp [dotProduct, LV]
  · simp only [Gen5.LM.toM, finSumFinEquiv_symm_last, finSumFinEquiv_symm_apply_castAdd, fromBlocks_apply₂₁,
      replicateRow_apply, Fin.val_last, Fin.coe_castSucc]
    rw [gram_getD L d c (by omega) (by omega), hLd,
      hLi, dot_sum _ _ n he (hbi c)]
    simp [mulVec, dotProduct, LM, LV, mul_comm]
  · simp only [Gen5.LM.toM, finSumFinEquiv_symm_last, finSumFinEquiv_symm_apply_castAdd, fromBlocks_apply₁₂,
      replicateCol_apply, Fin.val_last, Fin.coe_castSucc]
    rw [gram_getD L a d (by omega) (by omega), hLd,
      hLi, dot_sum _ _ n (hbi a) he]
    simp [mulVec, dotProduct, LM, LV]
  · simp only [Gen5.LM.toM, finSumFinEquiv_symm_apply_castAdd, fromBlocks_apply₁₁, Fin.coe_castSucc]
    rw [gram_getD L a c (by omega) (by omega), hLi, hLi, dot_sum _ _ n (hbi a) (hbi c)]
    simp [mul_apply, LM, transpose_apply]

end Gen6

#print axioms Gen6.bordered_det
#print axioms Gen6.bordered_detL
