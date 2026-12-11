import LRSpectrumFull.Sext6.Gen5.Nadm
import LRSpectrumFull.Sext6.Gen5.Ball5

/-!
# Lane B: critical plane, generic in `n`, the depth `k` and the rank   (2026-12-10)

`plane_gen`: a flag `hs` through `v`, a parent lattice with integer basis rows `Bz` (`m = d+1` rows, orthogonal to
`hs 0 … hs k`, positive Gram determinant, `m + k + 1 = n`), and child rows `Mc` (`d × m`) with `Mc (Bz hs_{k+1}) = 0` and
`det (Mc G Mcᵀ) = cᵀ adj(G) c` (`G = Bz Bzᵀ`, `c = Bz hs_{k+1}`; this is what `mOK` checks) put `v` in the real span of
the rows of `Mc Bz`. Gen5 `crit_plane` is `n = 5, k = 1, m = 3`; the Gen6 node is `n = 6, k = 2, m = 3`.
-/

namespace Gen5.Flag

open RealInnerProductSpace Matrix

variable {n : ℕ}

theorem inner_rows {r : ℕ} (U : Matrix (Fin r) (Fin n) ℤ) (i : Fin r) (y : Fin n → ℤ) :
    ⟪tl ((U.map (Int.cast : ℤ → ℝ)) i), emb y⟫ = (((U *ᵥ y) i : ℤ) : ℝ) := by
  rw [emb_eq, inner_tl]; simp [mulVec, dotProduct]

theorem det_cast {r : ℕ} (U : Matrix (Fin r) (Fin n) ℤ) :
    ((U.map (Int.cast : ℤ → ℝ)) * (U.map (Int.cast : ℤ → ℝ))ᵀ).det = (((U * Uᵀ).det : ℤ) : ℝ) := by
  have hmap : (U.map (Int.cast : ℤ → ℝ)) * (U.map (Int.cast : ℤ → ℝ))ᵀ = (U * Uᵀ).map (Int.cast : ℤ → ℝ) := by
    ext i j; simp [mul_apply, transpose_apply]
  rw [hmap, show ((U * Uᵀ).map (Int.cast : ℤ → ℝ)) = (Int.castRingHom ℝ).mapMatrix (U * Uᵀ) from rfl,
    ← RingHom.map_det]; rfl

theorem plane_gen (v : Fin n → ℤ) (hs : ℕ → Fin n → ℤ) (hF : IsFlag v hs) (k d : ℕ) (hk : k + 2 ≤ n - 1)
    (hdn : d + 1 + (k + 1) = n) (Bz : Matrix (Fin (d + 1)) (Fin n) ℤ)
    (hBort : ∀ j, j < k + 1 → Bz *ᵥ hs j = 0) (hD : 0 < (Bz * Bzᵀ).det)
    (Mc : Matrix (Fin d) (Fin (d + 1)) ℤ) (hMc : Mc *ᵥ (Bz *ᵥ hs (k + 1)) = 0)
    (hMdet : (Mc * (Bz * Bzᵀ) * Mcᵀ).det =
      (Bz *ᵥ hs (k + 1)) ⬝ᵥ ((Bz * Bzᵀ).adjugate *ᵥ (Bz *ᵥ hs (k + 1)))) :
    ∃ a : Fin d → ℝ, ∀ j, (v j : ℝ) = ∑ i, a i * ((Mc * Bz) i j : ℤ) := by
  have hGB : IsUnit ((Bz.map (Int.cast : ℤ → ℝ)) * (Bz.map (Int.cast : ℤ → ℝ))ᵀ).det := by
    rw [det_cast]; exact isUnit_iff_ne_zero.2 (by exact_mod_cast hD.ne')
  have hspan := rows_span v hs hF k (by omega) hdn _ hGB (fun i j hj => by
    rw [inner_rows, hBort j hj]; simp)
  have hmm : mm hs (k + 1) = (((Bz *ᵥ hs (k + 1)) ⬝ᵥ ((Bz * Bzᵀ).adjugate *ᵥ (Bz *ᵥ hs (k + 1))) : ℤ) : ℝ) /
      ((Bz * Bzᵀ).det : ℝ) := by
    rw [mm, proj, emb_eq, norm_proj_int Bz _ hspan hD]
  have hpos := mm_pos v hs hF (k + 1) (by omega)
  rw [hmm] at hpos
  have hN : 0 < (Bz *ᵥ hs (k + 1)) ⬝ᵥ ((Bz * Bzᵀ).adjugate *ᵥ (Bz *ᵥ hs (k + 1))) := by
    have hDr : (0 : ℝ) < (Bz * Bzᵀ).det := by exact_mod_cast hD
    exact_mod_cast (div_pos_iff_of_pos_right hDr).1 hpos
  set U := Mc * Bz
  have hUU : U * Uᵀ = Mc * (Bz * Bzᵀ) * Mcᵀ := by
    simp only [U, transpose_mul, Matrix.mul_assoc]
  have hGU : IsUnit ((U.map (Int.cast : ℤ → ℝ)) * (U.map (Int.cast : ℤ → ℝ))ᵀ).det := by
    rw [det_cast, hUU, hMdet]; exact isUnit_iff_ne_zero.2 (by exact_mod_cast hN.ne')
  have horth : ∀ i, ∀ j, j < k + 1 + 1 → ⟪tl ((U.map (Int.cast : ℤ → ℝ)) i), emb (hs j)⟫ = 0 := by
    intro i j hj
    rw [inner_rows]
    have : U *ᵥ hs j = 0 := by
      simp only [U, ← mulVec_mulVec]
      rcases Nat.lt_or_ge j (k + 1) with h | h
      · rw [hBort j h, mulVec_zero]
      · obtain rfl : j = k + 1 := by omega
        exact hMc
    rw [this]; simp
  obtain ⟨a, ha⟩ := vec_in_rows v hs hF (k + 1) (by omega) (d := d) (by omega) _ hGU horth
  exact ⟨a, fun j => by rw [ha j]; simp [U]⟩

end Gen5.Flag

#print axioms Gen5.Flag.plane_gen
