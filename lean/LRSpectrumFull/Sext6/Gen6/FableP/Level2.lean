import LRSpectrumFull.Sext6.Gen6.FableP.Level

/-!
# Lane B (2026-12-10): shared generic lemmas for `LFacts` (any `n`)

* `ball_point_n`: the centre `x = Bzᵀ t / 2⁴⁰` of a ball passing a `ballOK`-type test (threshold `1/s`) lies in `K`,
  is alive with radius `r/2³⁰`, and `⟪emb y, x⟫ = (t·(Bz y))/2⁴⁰`;
* `cs_n`: Cauchy–Schwarz for the class (box clause);
* `LFacts.sball`: the (S) clause at any level, for constants with `tailC (d-2) ≤ 3 sq / s3`.
-/

namespace Gen5.Flag

open RealInnerProductSpace Matrix

variable {n : ℕ}

theorem inner_row_n {d : ℕ} (Bz : Matrix (Fin d) (Fin n) ℤ) (i : Fin d) (y : Fin n → ℤ) :
    ⟪tl ((Bz.map (Int.cast : ℤ → ℝ)) i), emb y⟫ = ((Bz *ᵥ y) i : ℝ) := by
  rw [emb_eq, inner_tl]; simp [dotProduct, mulVec]

theorem ball_point_n {d : ℕ} (Bz : Matrix (Fin d) (Fin n) ℤ) (K : Submodule ℝ (E n))
    (hspan : Submodule.span ℝ (Set.range fun i => tl ((Bz.map (Int.cast : ℤ → ℝ)) i)) = K)
    (D : ℤ) (hD : 0 < D) (eD : (Bz * Bzᵀ).det = D)
    (t : Fin d → ℤ) (r : ℤ) (hr : 0 ≤ r) (s : ℕ) (hs0 : 0 < s)
    (hj : ∀ j : Fin n, 0 < (s : ℤ) * Gen5.dist (∑ i, t i * Bz i j) P40 - P40 ∧
      r * r * ((s : ℤ) * s) * P20 * ((fun i => Bz i j) ⬝ᵥ ((Bz * Bzᵀ).adjugate *ᵥ fun i => Bz i j)) ≤
        ((s : ℤ) * Gen5.dist (∑ i, t i * Bz i j) P40 - P40) *
        ((s : ℤ) * Gen5.dist (∑ i, t i * Bz i j) P40 - P40) * D) :
    ∃ x : E n, x ∈ K ∧ 0 ≤ (r : ℝ) / 2 ^ 30 ∧
      (∀ j : Fin n, (r : ℝ) / 2 ^ 30 *
        ‖K.starProjection (EuclideanSpace.single j (1 : ℝ))‖ ≤ dZ (x j) - 1 / s) ∧
      ∀ y : Fin n → ℤ, ⟪emb y, x⟫ = ((t ⬝ᵥ (Bz *ᵥ y) : ℤ) : ℝ) / 2 ^ 40 := by
  set B : Matrix (Fin d) (Fin n) ℝ := Bz.map (Int.cast : ℤ → ℝ)
  set tv : Fin d → ℝ := fun i => (t i : ℝ)
  set x : E n := (1 / 2 ^ 40 : ℝ) • tl (Bᵀ *ᵥ tv)
  have hxo : x ∈ K := by
    refine Submodule.smul_mem _ _ ?_
    rw [tl_mulVec_transpose, ← hspan]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hxj : ∀ j : Fin n, x j = ((∑ i, t i * Bz i j : ℤ) : ℝ) / 2 ^ 40 := by
    intro j
    simp [x, tl, B, tv, mulVec, dotProduct, transpose_apply]
    rw [Finset.mul_sum, Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hDr : (0 : ℝ) < D := by exact_mod_cast hD
  have hsr : (0 : ℝ) < s := by exact_mod_cast hs0
  refine ⟨x, hxo, by positivity, fun j => ?_, fun y => ?_⟩
  · obtain ⟨ha, hle⟩ := hj j
    set a := (s : ℤ) * Gen5.dist (∑ i, t i * Bz i j) P40 - P40
    have hw : ‖K.starProjection (EuclideanSpace.single j (1 : ℝ))‖ ^ 2 =
        (((fun i => Bz i j) ⬝ᵥ ((Bz * Bzᵀ).adjugate *ᵥ fun i => Bz i j) : ℤ) : ℝ) / D := by
      have e : EuclideanSpace.single j (1 : ℝ) = tl fun i => (((Pi.single j 1 : Fin n → ℤ) i : ℤ) : ℝ) := by
        ext i; simp [tl, EuclideanSpace.single, Pi.single_apply]
      rw [e, norm_proj_int Bz _ hspan (by rw [eD]; exact hD), eD]
      simp; rfl
    have hdz : dZ (x j) - 1 / s = (a : ℝ) / (s * 2 ^ 40) := by
      rw [hxj, show ((2 : ℝ) ^ 40) = ((2 ^ 40 : ℕ) : ℝ) by norm_num, dZ_intdiv _ _ (by norm_num)]
      simp only [a, P40]; push_cast; field_simp
    rw [hdz]
    have hapos : (0 : ℝ) < a := by exact_mod_cast ha
    have hle' : (r : ℝ) * r * ((s : ℝ) * s) * 2 ^ 20 *
        (((fun i => Bz i j) ⬝ᵥ ((Bz * Bzᵀ).adjugate *ᵥ fun i => Bz i j) : ℤ) : ℝ) ≤ (a : ℝ) * a * D := by
      have := hle; rw [← P20_real]; exact_mod_cast this
    apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (two_ne_zero)).1
    rw [mul_pow, hw]
    rw [div_pow, div_pow, mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  · rw [inner_emb_apply]
    simp only [x, PiLp.smul_apply, tl, smul_eq_mul, B, tv, mulVec, dotProduct, transpose_apply, map_apply]
    push_cast
    simp only [Finset.mul_sum, Finset.sum_div]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring

theorem cs_n {d : ℕ} (Bz : Matrix (Fin d) (Fin n) ℤ) (K : Submodule ℝ (E n))
    (hspan : Submodule.span ℝ (Set.range fun i => tl ((Bz.map (Int.cast : ℤ → ℝ)) i)) = K)
    (hD : 0 < (Bz * Bzᵀ).det) (y : Fin n → ℤ) (i : Fin d) :
    (Bz *ᵥ y) i * (Bz *ᵥ y) i * (Bz * Bzᵀ).det ≤
      (Bz * Bzᵀ) i i * ((Bz *ᵥ y) ⬝ᵥ ((Bz * Bzᵀ).adjugate *ᵥ (Bz *ᵥ y))) := by
  set a := tl ((Bz.map (Int.cast : ℤ → ℝ)) i)
  have ha : a ∈ K := by rw [← hspan]; exact Submodule.subset_span ⟨i, rfl⟩
  set p := K.starProjection (emb y)
  have hci : ((Bz *ᵥ y) i : ℝ) = ⟪a, p⟫ := by
    rw [← inner_row_n]
    have h := Submodule.inner_right_of_mem_orthogonal ha (Submodule.sub_starProjection_mem_orthogonal (K := K) (emb y))
    rw [inner_sub_right] at h
    show ⟪a, emb y⟫ = ⟪a, p⟫
    linarith
  have hp : ‖p‖ ^ 2 = (((Bz *ᵥ y) ⬝ᵥ ((Bz * Bzᵀ).adjugate *ᵥ (Bz *ᵥ y)) : ℤ) : ℝ) / ((Bz * Bzᵀ).det : ℝ) := by
    simp only [p]; rw [emb_eq, norm_proj_int Bz K hspan hD]
  have haa : ‖a‖ ^ 2 = ((Bz * Bzᵀ) i i : ℝ) := by
    rw [norm_sq_tl]; simp [dotProduct, mul_apply, transpose_apply]
  have hcs : ⟪a, p⟫ ^ 2 ≤ ‖a‖ ^ 2 * ‖p‖ ^ 2 := by
    have := abs_real_inner_le_norm a p
    rw [← mul_pow, ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) this 2
  rw [← hci, haa, hp] at hcs
  have hDr : (0 : ℝ) < (Bz * Bzᵀ).det := by exact_mod_cast hD
  have : ((Bz *ᵥ y) i : ℝ) ^ 2 * (Bz * Bzᵀ).det ≤ ((Bz * Bzᵀ) i i : ℝ) *
      (((Bz *ᵥ y) ⬝ᵥ ((Bz * Bzᵀ).adjugate *ᵥ (Bz *ᵥ y)) : ℤ) : ℝ) := by
    have := mul_le_mul_of_nonneg_right hcs hDr.le
    rwa [mul_assoc, div_mul_cancel₀ _ hDr.ne'] at this
  have h2 : (((Bz *ᵥ y) i * (Bz *ᵥ y) i * (Bz * Bzᵀ).det : ℤ) : ℝ) ≤
      (((Bz * Bzᵀ) i i * ((Bz *ᵥ y) ⬝ᵥ ((Bz * Bzᵀ).adjugate *ᵥ (Bz *ᵥ y))) : ℤ) : ℝ) := by
    push_cast at this ⊢; nlinarith
  exact_mod_cast h2

namespace LFacts

variable {hs : ℕ → Fin n → ℤ} {k d : ℕ} {Bz : Matrix (Fin d) (Fin n) ℤ} {A : Matrix (Fin d) (Fin d) ℤ}
  {D Dm : ℤ} {e : Fin n → ℤ}

/-- **(S)** at any level with `d ≥ 3`: for an alive ball `(x, r/2³⁰)` with `⟪h_{k+1}, x⟫ = T / 2⁴⁰` and
`dist(T, 2⁴⁰) ≤ 1024 u`, a non-lonely `v` gives `s3 r² N < sq D 2⁶⁰ + s3 D u²`, whenever `tailC (d-2) ≤ 3 sq / s3`. -/
theorem sball (F : LFacts hs k d Bz A D Dm e) (hd3 : 3 ≤ d) (v : Fin n → ℤ) (hv : v ≠ 0) (hF : IsFlag v hs)
    (θ : ℝ) (hNL : ¬ ∃ t : ℝ, ∀ j, θ ≤ dZ ((v j : ℝ) * t))
    (r : ℤ) (x : E n) (hx : x ∈ (Lsp hs (k + 1))ᗮ) (hr : 0 ≤ (r : ℝ) / 2 ^ 30)
    (hball : ∀ j : Fin n, (r : ℝ) / 2 ^ 30 *
      ‖(Lsp hs (k + 1))ᗮ.starProjection (EuclideanSpace.single j (1 : ℝ))‖ ≤ dZ (x j) - θ)
    (T : ℤ) (hT : ⟪emb (hs (k + 1)), x⟫ = (T : ℝ) / 2 ^ 40) (u : ℤ) (hu : Gen5.dist T P40 ≤ 1024 * u)
    (sq s3 : ℤ) (hs3 : 0 < s3) (hC : tailC (d - 2) ≤ 3 * (sq : ℝ) / s3) :
    s3 * (r * r) * qN Bz A (hs (k + 1)) < sq * D * P60 + s3 * D * (u * u) := by
  by_contra hcon
  push_neg at hcon
  apply hNL
  have hint : ∀ i < k + 1, ∃ z : ℤ, ⟪emb (hs i), x⟫ = z := fun i hi =>
    ⟨0, by rw [Int.cast_zero]; exact Submodule.inner_right_of_mem_orthogonal (mem_Lsp_of_lt hs hi) hx⟩
  refine alive_lonely_S v hv hs hF (k + 1) (by have := F.hd; omega) x hint θ _ hr hball ?_
  have hm := F.mm_eq v hF
  have hN : (0 : ℝ) < qN Bz A (hs (k + 1)) := by exact_mod_cast F.Npos v hF
  have hDr : (0 : ℝ) < D := by exact_mod_cast F.Dpos
  have hs3r : (0 : ℝ) < s3 := by exact_mod_cast hs3
  have hmp := mm_pos v hs hF (k + 1) F.hk1
  have htail := tail_next v hs hF (k + 1) (d - 2) (by have := F.hd; omega) (by have := F.hd; omega)
  rw [show k + 1 + 1 + (d - 2) = n - 1 by have := F.hd; omega] at htail
  have hd0 : 0 ≤ Gen5.dist T P40 := (Gen5.two_dist_le T P40 (by norm_num [P40])).1
  have hdz : dZ ⟪emb (hs (k + 1)), x⟫ = (Gen5.dist T P40 : ℝ) / 2 ^ 40 := by
    rw [hT, show ((2 : ℝ) ^ 40) = ((2 ^ 40 : ℕ) : ℝ) by norm_num, dZ_intdiv _ _ (by norm_num)]
    try norm_num [P40]
  have hu0 : (0 : ℝ) ≤ u := by
    have : (0 : ℤ) ≤ u := by omega
    exact_mod_cast this
  have hdz2 : dZ ⟪emb (hs (k + 1)), x⟫ ^ 2 ≤ ((u : ℝ) / 2 ^ 30) ^ 2 := by
    rw [hdz]
    apply pow_le_pow_left₀ (by positivity)
    have : (Gen5.dist T P40 : ℝ) ≤ 1024 * u := by exact_mod_cast hu
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  have hc : (sq : ℝ) * D * 2 ^ 60 + s3 * D * (u * u) ≤ s3 * (r * r) * qN Bz A (hs (k + 1)) := by
    rw [← P60_real]; exact_mod_cast hcon
  have hC0 : 0 ≤ tailC (d - 2) := Finset.sum_nonneg fun j _ => by positivity
  have e3 : dZ ⟪emb (hs (k + 1)), x⟫ ^ 2 / mm hs (k + 1) ≤ ((u : ℝ) / 2 ^ 30) ^ 2 / mm hs (k + 1) :=
    div_le_div_of_nonneg_right hdz2 hmp.le
  have e4 : tailC (d - 2) / (3 * mm hs (k + 1)) ≤ (3 * (sq : ℝ) / s3) / (3 * mm hs (k + 1)) :=
    div_le_div_of_nonneg_right hC (by positivity)
  have e2 : ((u : ℝ) / 2 ^ 30) ^ 2 / mm hs (k + 1) + (3 * (sq : ℝ) / s3) / (3 * mm hs (k + 1)) ≤
      ((r : ℝ) / 2 ^ 30) ^ 2 := by
    rw [hm, div_pow, div_pow]
    set N : ℝ := ((qN Bz A (hs (k + 1)) : ℤ) : ℝ)
    rw [show ((u : ℝ) ^ 2 / (2 ^ 30) ^ 2) / (N / D) + 3 * (sq : ℝ) / s3 / (3 * (N / D)) =
      (s3 * u ^ 2 * D + 2 ^ 60 * sq * D) / (s3 * 2 ^ 60 * N) by field_simp]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  linarith

end LFacts

end Gen5.Flag

#print axioms Gen5.Flag.ball_point_n
#print axioms Gen5.Flag.cs_n
#print axioms Gen5.Flag.LFacts.sball
