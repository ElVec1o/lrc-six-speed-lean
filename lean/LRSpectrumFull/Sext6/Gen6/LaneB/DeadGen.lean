import LRSpectrumFull.Sext6.Gen6.LaneB.PlaneGen
import LRSpectrumFull.Sext6.Gen5.Dead

/-!
# Lane B: S+ (dead) certificates, generic in `n`, depth, rank and level   (2026-12-10)

`dead_gen`: parent rows `Bz` (`m` rows, `⊥ hs₀ … hs_k`, `m + k + 1 = n`, `G = Bz Bzᵀ`, `D = det G > 0`), child class
`c = Bz hs_{k+1}`, `N = cᵀ adj G c`, and an S+ point `τ` (`c·τ ≡ 0 mod 2⁴⁰`) with, for every coordinate `j`
(`β_j` = column `j` of `Bz`, `w_j = β_jᵀ adj G β_j`, `q_j = β_jᵀ adj G c`, `d_j = dist(τ·β_j, 2⁴⁰)`):
`2⁴⁰ ≤ s d_j` and `pn s² 2⁸⁰ (w_j N − q_j²) ≤ 3 pd N² (s d_j − 2⁴⁰)²`; plus the tail bound
`Σ_{k+2 ≤ i < n−1} 1/(4 m_i) ≤ pn/(3 pd) · 1/m_{k+1}`. Then `v` is lonely at level `1/s`.
Gen5 `dead_rep` is `n = s = 5`, `k = 1`, `pn = pd = 1` (tail = one `kz_step`).
-/

namespace Gen5.Flag

open RealInnerProductSpace Matrix

variable {n : ℕ}

theorem quad_polar {m : ℕ} (A : Matrix (Fin m) (Fin m) ℤ) (hA : Aᵀ = A) (p c : Fin m → ℤ) :
    2 * (p ⬝ᵥ (A *ᵥ c)) = (p + c) ⬝ᵥ (A *ᵥ (p + c)) - p ⬝ᵥ (A *ᵥ p) - c ⬝ᵥ (A *ᵥ c) := by
  have hsym : c ⬝ᵥ (A *ᵥ p) = p ⬝ᵥ (A *ᵥ c) := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hA, dotProduct_comm]
  rw [mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add, hsym]; ring

theorem dead_gen (v : Fin n → ℤ) (hv : v ≠ 0) (hs : ℕ → Fin n → ℤ) (hF : IsFlag v hs) (k m : ℕ)
    (hk : k + 2 ≤ n - 1) (hmn : m + (k + 1) = n) (Bz : Matrix (Fin m) (Fin n) ℤ)
    (hBort : ∀ j, j < k + 1 → Bz *ᵥ hs j = 0) (hD : 0 < (Bz * Bzᵀ).det)
    (s : ℕ) (hs3 : 1 ≤ s) (pn pd : ℤ) (hpn : 0 < pn) (hpd : 0 < pd)
    (htail : ∑ i ∈ Finset.Ico (k + 2) (n - 1), 1 / (4 * mm hs i) ≤ (pn : ℝ) / (3 * pd) / mm hs (k + 1))
    (tau : Fin m → ℤ) (hmod : ((Bz *ᵥ hs (k + 1)) ⬝ᵥ tau) % P40 = 0)
    (hcol : ∀ j : Fin n,
      P40 ≤ s * Gen5.dist (tau ⬝ᵥ (fun i => Bz i j)) P40 ∧
      pn * s * s * P40 * P40 * ((fun i => Bz i j) ⬝ᵥ ((Bz * Bzᵀ).adjugate *ᵥ (fun i => Bz i j)) *
          ((Bz *ᵥ hs (k + 1)) ⬝ᵥ ((Bz * Bzᵀ).adjugate *ᵥ (Bz *ᵥ hs (k + 1)))) -
        ((fun i => Bz i j) ⬝ᵥ ((Bz * Bzᵀ).adjugate *ᵥ (Bz *ᵥ hs (k + 1)))) ^ 2) ≤
      3 * pd * ((Bz *ᵥ hs (k + 1)) ⬝ᵥ ((Bz * Bzᵀ).adjugate *ᵥ (Bz *ᵥ hs (k + 1)))) ^ 2 *
        (s * Gen5.dist (tau ⬝ᵥ (fun i => Bz i j)) P40 - P40) ^ 2) :
    ∃ t : ℝ, ∀ j, (1 : ℝ) / s ≤ dZ ((v j : ℝ) * t) := by
  set G := Bz * Bzᵀ
  set A := G.adjugate
  set c := Bz *ᵥ hs (k + 1)
  set N := c ⬝ᵥ (A *ᵥ c)
  have hGB : IsUnit ((Bz.map (Int.cast : ℤ → ℝ)) * (Bz.map (Int.cast : ℤ → ℝ))ᵀ).det := by
    rw [det_cast]; exact isUnit_iff_ne_zero.2 (by exact_mod_cast hD.ne')
  have hspan := rows_span v hs hF k (by omega) hmn _ hGB (fun i j hj => by
    rw [inner_rows, hBort j hj]; simp)
  have hDr : (0 : ℝ) < G.det := by exact_mod_cast hD
  have hnp : ∀ y : Fin n → ℤ, ‖proj hs (k + 1) (emb y)‖ ^ 2 =
      (((Bz *ᵥ y) ⬝ᵥ (A *ᵥ (Bz *ᵥ y)) : ℤ) : ℝ) / (G.det : ℝ) := by
    intro y; rw [proj, emb_eq, norm_proj_int Bz _ hspan hD]
  have hmm : mm hs (k + 1) = (N : ℝ) / G.det := hnp _
  have hmpos := mm_pos v hs hF (k + 1) (by omega)
  have hNr : (0 : ℝ) < N := by rw [hmm] at hmpos; exact (div_pos_iff_of_pos_right hDr).1 hmpos
  have hg := proj_ne_zero v hs hF (k + 1) (by omega)
  -- the point
  set B : Matrix (Fin m) (Fin n) ℝ := Bz.map (Int.cast : ℤ → ℝ)
  set x : E n := (1 / 2 ^ 40 : ℝ) • tl (Bᵀ *ᵥ (fun i => (tau i : ℝ)))
  have hxo : x ∈ (Lsp hs (k + 1))ᗮ := by
    refine Submodule.smul_mem _ _ ?_
    rw [tl_mulVec_transpose, ← hspan]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hxj : ∀ j : Fin n, x j = (((tau ⬝ᵥ (fun i => Bz i j)) : ℤ) : ℝ) / 2 ^ 40 := by
    intro j
    simp only [x, PiLp.smul_apply, tl, smul_eq_mul, B, mulVec, dotProduct, transpose_apply, map_apply]
    push_cast
    rw [Finset.mul_sum, Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hx2 : ⟪emb (hs (k + 1)), x⟫ = ((c ⬝ᵥ tau : ℤ) : ℝ) / 2 ^ 40 := by
    rw [inner_emb_apply]
    simp only [x, PiLp.smul_apply, tl, smul_eq_mul, B, mulVec, dotProduct, transpose_apply, map_apply, c]
    push_cast
    rw [Finset.sum_div]
    simp only [Finset.mul_sum, Finset.sum_mul, Finset.sum_div]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  have hint : ∀ i < k + 2, ∃ z : ℤ, ⟪emb (hs i), x⟫ = z := by
    intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
    · exact ⟨0, by
        rw [Int.cast_zero]
        exact Submodule.inner_right_of_mem_orthogonal (mem_Lsp_of_lt hs hi) hxo⟩
    · obtain ⟨z, hz⟩ := Int.dvd_of_emod_eq_zero hmod
      refine ⟨z, ?_⟩
      rw [hx2, hz]; push_cast; rw [Gen5.P40_real]; field_simp
  have hAsym : Aᵀ = A := by simp only [A, G]; rw [adjugate_transpose, transpose_mul, transpose_transpose]
  have hsingle : ∀ j : Fin n, EuclideanSpace.single j (1 : ℝ) = emb (Pi.single j 1) := by
    intro j; ext i; simp [emb, EuclideanSpace.single, Pi.single_apply]
  have hcolv : ∀ j : Fin n, Bz *ᵥ Pi.single j 1 = fun i => Bz i j := by
    intro j; funext i; simp [mulVec_single_one, transpose_apply]
  have hP : (0 : ℝ) < (pn : ℝ) / (3 * pd) / mm hs (k + 1) := by
    have : (0 : ℝ) < pn := by exact_mod_cast hpn
    have : (0 : ℝ) < pd := by exact_mod_cast hpd
    positivity
  refine alive_lonely v hv hs hF (k + 2) (by omega) x hint (1 / s)
    (Real.sqrt ((pn : ℝ) / (3 * pd) / mm hs (k + 1))) (Real.sqrt_nonneg _) (fun j => ?_)
    (by rw [Real.sq_sqrt hP.le]; exact htail)
  obtain ⟨hd1, hd2⟩ := hcol j
  set d := Gen5.dist (tau ⬝ᵥ (fun i => Bz i j)) P40
  set p : Fin m → ℤ := fun i => Bz i j
  set q := p ⬝ᵥ (A *ᵥ c)
  set w := p ⬝ᵥ (A *ᵥ p)
  have hw2 : ‖proj hs (k + 1) (emb (Pi.single j 1))‖ ^ 2 = (w : ℝ) / G.det := by rw [hnp, hcolv]
  have hwsum : ‖proj hs (k + 1) (emb (Pi.single j 1) + emb (hs (k + 1)))‖ ^ 2 =
      (((p + c) ⬝ᵥ (A *ᵥ (p + c)) : ℤ) : ℝ) / G.det := by
    have e : emb (Pi.single j 1) + emb (hs (k + 1)) = emb (Pi.single j 1 + hs (k + 1)) := by
      ext i; simp [emb]
    rw [e, hnp, mulVec_add, hcolv]
  have hq : (2 * q : ℤ) = (p + c) ⬝ᵥ (A *ᵥ (p + c)) - w - N := quad_polar A hAsym p c
  have hinn : ⟪proj hs (k + 1) (emb (Pi.single j 1)), proj hs (k + 1) (emb (hs (k + 1)))⟫ = (q : ℝ) / G.det := by
    rw [proj, proj, inner_proj_polar, ← proj, ← proj, ← proj, hwsum, hw2, hnp]
    have : (2 * (q : ℝ)) = (((p + c) ⬝ᵥ (A *ᵥ (p + c)) : ℤ) : ℝ) - w - N := by exact_mod_cast hq
    field_simp
    linarith
  have hw3 : ‖proj hs (k + 2) (emb (Pi.single j 1))‖ ^ 2 = ((w : ℝ) * N - (q : ℝ) ^ 2) / (G.det * N) := by
    rw [norm_proj_succ_sq hs (k + 1) _ hg, hw2, hinn,
      show ‖proj hs (k + 1) (emb (hs (k + 1)))‖ ^ 2 = mm hs (k + 1) from rfl, hmm]
    field_simp
  have hsr : (1 : ℝ) ≤ s := by exact_mod_cast hs3
  have hdz : dZ (x j) - 1 / s = (((s * d - P40 : ℤ)) : ℝ) / (s * 2 ^ 40) := by
    rw [hxj, show ((2 : ℝ) ^ 40) = ((2 ^ 40 : ℕ) : ℝ) by norm_num, dZ_intdiv _ _ (by norm_num)]
    simp only [d, P40]; push_cast; field_simp
  rw [hsingle, show (Lsp hs (k + 2))ᗮ.starProjection (emb (Pi.single j 1)) =
    proj hs (k + 2) (emb (Pi.single j 1)) from rfl, hdz]
  have ha0 : (0 : ℝ) ≤ ((s * d - P40 : ℤ) : ℝ) := by exact_mod_cast (by omega : (0 : ℤ) ≤ s * d - P40)
  have hle : ((pn * s * s * P40 * P40 * (w * N - q ^ 2) : ℤ) : ℝ) ≤ ((3 * pd * N ^ 2 * (s * d - P40) ^ 2 : ℤ) : ℝ) := by
    exact_mod_cast hd2
  set a : ℝ := ((s * d - P40 : ℤ) : ℝ)
  have hpnr : (0 : ℝ) < pn := by exact_mod_cast hpn
  have hpdr : (0 : ℝ) < pd := by exact_mod_cast hpd
  have hav : ((s * d - P40 : ℤ) : ℝ) = a := rfl
  push_cast at hle
  rw [Gen5.P40_real] at hle
  have hle' : (pn : ℝ) * s * s * 2 ^ 40 * 2 ^ 40 * ((w : ℝ) * N - (q : ℝ) ^ 2) ≤ 3 * pd * (N : ℝ) ^ 2 * a ^ 2 := by
    have : a = (s : ℝ) * d - 2 ^ 40 := by simp only [a]; push_cast; rw [Gen5.P40_real]
    rw [this]; linarith
  apply (pow_le_pow_iff_left₀ (by positivity) (div_nonneg ha0 (by positivity)) two_ne_zero).1
  rw [mul_pow, Real.sq_sqrt hP.le, hw3, hmm, div_pow]
  have e : (pn : ℝ) / (3 * pd) / ((N : ℝ) / G.det) * (((w : ℝ) * N - (q : ℝ) ^ 2) / (G.det * N)) =
      pn * (w * N - q ^ 2) / (3 * pd * N ^ 2) := by field_simp
  rw [e, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [hle']

end Gen5.Flag

#print axioms Gen5.Flag.dead_gen
