import LRSpectrumFull.Sext6.Gen5.Ball5

/-!
# Gen5 lane B: S+ (dead children), FABLE_STAGE3 Section 4.2   (2026-12-10)

* `norm_proj_succ_sq` (generic `n`) — the weight identity: `|π_{k+1} y|² = |π_k y|² − ⟪π_k y, g⟫² / |g|²`,
  `g = π_k(h_{k+1})`.
* `inner_proj_polar` — polarisation for a projection.
* `dead_rep` (`n = 5`) — if a child of a certified rep passes `deadOK` and `v ≠ 0` has a flag through the rep whose
  depth-3 class is the child, then `v` is lonely (all runners ≥ 1/5 at some time). Proof: the point
  `x = τB/2⁴⁰` is integral on `h₁,h₂,h₃`, alive in the child torus with radius `r² = 1/(3 m₃)` (child weights by
  the weight identity), and `Σ_{i ≥ 3} 1/(4 m_i) = 1/(4 m₄) ≤ 1/(3 m₃)` by the KZ step; Lemma 14.2 at depth 3.
-/

namespace Gen5.Flag

open RealInnerProductSpace

variable {n : ℕ}

/-- **Weight identity** (generic). -/
theorem norm_proj_succ_sq (hs : ℕ → Fin n → ℤ) (k : ℕ) (y : E n) (hg : proj hs k (emb (hs k)) ≠ 0) :
    ‖proj hs (k + 1) y‖ ^ 2 = ‖proj hs k y‖ ^ 2 -
      ⟪proj hs k y, proj hs k (emb (hs k))⟫ ^ 2 / ‖proj hs k (emb (hs k))‖ ^ 2 := by
  rw [proj_succ hs k y hg]
  set g := proj hs k (emb (hs k))
  set p := proj hs k y
  have hg2 : ‖g‖ ^ 2 ≠ 0 := by positivity
  rw [@norm_sub_sq_real, norm_smul, inner_smul_right, Real.norm_eq_abs, mul_pow, sq_abs]
  field_simp
  ring

theorem inner_proj_polar (K : Submodule ℝ (E n)) (a b : E n) :
    ⟪K.starProjection a, K.starProjection b⟫ =
      (‖K.starProjection (a + b)‖ ^ 2 - ‖K.starProjection a‖ ^ 2 - ‖K.starProjection b‖ ^ 2) / 2 := by
  rw [map_add, @norm_add_sq_real]; ring

end Gen5.Flag

namespace Gen5

open Matrix RealInnerProductSpace

/-- explicit Gram list of a rep -/
theorem rep_gram (R : Rep) (hR : repDataOK R = true) :
    ∃ r0 r1 r2 : List Int, R.b = [r0, r1, r2] ∧ r0.length = 5 ∧ r1.length = 5 ∧ r2.length = 5 ∧
      R.adj = adj3 [dot r0 r0, dot r0 r1, dot r0 r2, dot r0 r1, dot r1 r1, dot r1 r2,
        dot r0 r2, dot r1 r2, dot r2 r2] := by
  simp only [repDataOK, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true] at hR
  have lb : R.b.length = 3 := by tauto
  have lrow : ∀ x ∈ R.b, x.length = 5 := hR.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
  have hg : R.g = flat (gram R.b) := by tauto
  have hadj : R.adj = adj3 R.g := by tauto
  obtain ⟨r0, r1, r2, hb⟩ := List.length_eq_three.1 lb
  refine ⟨r0, r1, r2, hb, lrow r0 (by simp [hb]), lrow r1 (by simp [hb]), lrow r2 (by simp [hb]), ?_⟩
  rw [hadj, hg, hb]
  have c10 : dot r1 r0 = dot r0 r1 := dot_comm _ _
  have c20 : dot r2 r0 = dot r0 r2 := dot_comm _ _
  have c21 : dot r2 r1 = dot r1 r2 := dot_comm _ _
  simp [gram, flat, c10, c20, c21]

/-- the checker's `quad` on a rep's adjugate is `adjN` -/
theorem quad_adjN (R : Rep) (hR : repDataOK R = true) (x y z : Int) :
    quad R.adj [x, y, z] = adjN R x y z := by
  obtain ⟨r0, r1, r2, -, -, -, -, ha⟩ := rep_gram R hR
  rw [adjN, ha]
  simp [quad, matVec, dot, adj3, List.range_succ]
  ring

/-- the S+ cross term `q_j` is the polarisation of `adjN` -/
theorem qj_polar (R : Rep) (hR : repDataOK R = true) (j : Fin 5) (x y z : Int) :
    2 * dot (col R.b j) (matVec (rows3 R.adj) [x, y, z]) =
      adjN R (M3 R.b 0 j + x) (M3 R.b 1 j + y) (M3 R.b 2 j + z) -
      adjN R (M3 R.b 0 j) (M3 R.b 1 j) (M3 R.b 2 j) - adjN R x y z := by
  obtain ⟨r0, r1, r2, hb, -, -, -, ha⟩ := rep_gram R hR
  simp only [adjN, ha, hb, M3]
  fin_cases j <;> simp [col, matVec, rows3, dot, adj3] <;> ring

theorem dead_rep (R : Rep) (hR : repDataOK R = true) (v : Fin 5 → ℤ) (hv : v ≠ 0) (hs : ℕ → Fin 5 → ℤ)
    (hF : Flag.IsFlag v hs) (h0 : hs 0 = V5 R.h1) (h1 : hs 1 = V5 R.h2) (tau : List Int)
    (hd : deadOK R [(M3 R.b *ᵥ hs 2) 0, (M3 R.b *ᵥ hs 2) 1, (M3 R.b *ᵥ hs 2) 2] tau
      (quad R.adj [(M3 R.b *ᵥ hs 2) 0, (M3 R.b *ᵥ hs 2) 1, (M3 R.b *ᵥ hs 2) 2]) = true) :
    ∃ t : ℝ, ∀ j, (1 : ℝ) / 5 ≤ Flag.dZ ((v j : ℝ) * t) := by
  obtain ⟨hspan, eD, eN, ewn⟩ := rep_core R hR v hs hF h0 h1
  have hRD : 0 < R.D := by
    simp only [repDataOK, Bool.and_eq_true, decide_eq_true_eq] at hR; tauto
  have hRDr : (0 : ℝ) < R.D := by exact_mod_cast hRD
  set Bz := M3 R.b with hBz
  set c := Bz *ᵥ hs 2 with hc
  set N := adjN R (c 0) (c 1) (c 2) with hN
  rw [quad_adjN R hR] at hd
  have hm2 := mm2_rep R hR v hs hF h0 h1
  have hmpos := Flag.mm_pos v hs hF 2 (by norm_num)
  have hkz := Flag.kz_step v hs hF 2 (by norm_num)
  have hNr : (0 : ℝ) < N := by
    rw [hm2] at hmpos; exact (div_pos_iff_of_pos_right hRDr).1 hmpos
  -- unpack the S+ certificate
  simp only [deadOK, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range, forceI_eq,
    decide_eq_true_eq] at hd
  obtain ⟨⟨hlt, hmod⟩, hj⟩ := hd
  obtain ⟨t0, t1, t2, ht⟩ := List.length_eq_three.1 hlt
  obtain ⟨r0, r1, r2, hbb, l0, l1, l2, -⟩ := rep_gram R hR
  -- the point
  set B : Matrix (Fin 3) (Fin 5) ℝ := Bz.map (Int.cast : ℤ → ℝ)
  set tv : Fin 3 → ℝ := ![(t0 : ℝ), t1, t2]
  set x : Flag.E 5 := (1 / 2 ^ 40 : ℝ) • Flag.tl (Bᵀ *ᵥ tv)
  have hxo : x ∈ (Flag.Lsp hs 2)ᗮ := by
    refine Submodule.smul_mem _ _ ?_
    rw [Flag.tl_mulVec_transpose, ← hspan]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hcol : ∀ j : Fin 5, dot tau (col R.b j) = t0 * Bz 0 j + t1 * Bz 1 j + t2 * Bz 2 j := by
    intro j; simp [ht, hbb, col, dot, Bz, M3]; ring
  have hxj : ∀ j : Fin 5, x j = ((dot tau (col R.b j) : ℤ) : ℝ) / 2 ^ 40 := by
    intro j
    rw [hcol]
    simp [x, Flag.tl, B, tv, mulVec, dotProduct, Fin.sum_univ_three, transpose_apply]
    ring
  have hx2 : ⟪Flag.emb (hs 2), x⟫ = ((dot [c 0, c 1, c 2] tau : ℤ) : ℝ) / 2 ^ 40 := by
    rw [Flag.inner_emb_apply]
    simp only [x, PiLp.smul_apply, Flag.tl, smul_eq_mul, B, tv, mulVec, dotProduct, Fin.sum_univ_three,
      transpose_apply, map_apply, c]
    simp [ht, Fin.sum_univ_five, dot, Bz, mulVec, dotProduct]
    push_cast
    ring
  -- `x` is integral on the flag up to depth 3
  have hint : ∀ i < 3, ∃ z : ℤ, ⟪Flag.emb (hs i), x⟫ = z := by
    intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
    · exact ⟨0, by
        rw [Int.cast_zero]
        exact Submodule.inner_right_of_mem_orthogonal (Flag.mem_Lsp_of_lt hs hi) hxo⟩
    · obtain ⟨z, hz⟩ := Int.dvd_of_emod_eq_zero hmod
      refine ⟨z, ?_⟩
      rw [hx2, hz]; push_cast; rw [P40_real]; field_simp
  -- the child weights
  have hg := Flag.proj_ne_zero v hs hF 2 (by norm_num)
  have hDpos : 0 < (Bz * Bzᵀ).det := by rw [eD]; exact hRD
  have hnp : ∀ y : Fin 5 → ℤ, ‖Flag.proj hs 2 (Flag.emb y)‖ ^ 2 =
      (adjN R ((Bz *ᵥ y) 0) ((Bz *ᵥ y) 1) ((Bz *ᵥ y) 2) : ℝ) / R.D := by
    intro y
    rw [Flag.proj, Flag.emb_eq, Flag.norm_proj_int Bz _ hspan hDpos, eN, eD]
  have hsingle : ∀ j : Fin 5, EuclideanSpace.single j (1 : ℝ) = Flag.emb (Pi.single j 1) := by
    intro j; ext i; simp [Flag.emb, EuclideanSpace.single, Pi.single_apply]
  have hcolv : ∀ (j : Fin 5) (i : Fin 3), (Bz *ᵥ Pi.single j 1) i = Bz i j := by
    intro j i; simp [mulVec_single_one, transpose_apply]
  refine Flag.alive_lonely v hv hs hF 3 (by norm_num) x hint (1 / 5) (Real.sqrt (R.D / (3 * N)))
    (Real.sqrt_nonneg _) (fun j => ?_) ?_
  · obtain ⟨hd1, hd2⟩ := hj j j.2
    set d := dist (dot tau (col R.b ↑j)) P40
    set q := dot (col R.b ↑j) (matVec (rows3 R.adj) [c 0, c 1, c 2])
    set p := fun i => Bz i j
    -- weights
    have hw2 : ‖Flag.proj hs 2 (Flag.emb (Pi.single j 1))‖ ^ 2 = (adjN R (p 0) (p 1) (p 2) : ℝ) / R.D := by
      rw [hnp]; simp only [hcolv]; rfl
    have hwh : ‖Flag.proj hs 2 (Flag.emb (hs 2))‖ ^ 2 = (N : ℝ) / R.D := hnp _
    have hwsum : ‖Flag.proj hs 2 (Flag.emb (Pi.single j 1) + Flag.emb (hs 2))‖ ^ 2 =
        (adjN R (p 0 + c 0) (p 1 + c 1) (p 2 + c 2) : ℝ) / R.D := by
      have e : Flag.emb (Pi.single j 1) + Flag.emb (hs 2) = Flag.emb (Pi.single j 1 + hs 2) := by
        ext i; simp [Flag.emb]
      rw [e, hnp]
      simp only [mulVec_add, Pi.add_apply, hcolv]; rfl
    have hq : (2 * q : ℤ) = adjN R (p 0 + c 0) (p 1 + c 1) (p 2 + c 2) - adjN R (p 0) (p 1) (p 2) - N :=
      qj_polar R hR j (c 0) (c 1) (c 2)
    have hinn : ⟪Flag.proj hs 2 (Flag.emb (Pi.single j 1)), Flag.proj hs 2 (Flag.emb (hs 2))⟫ =
        (q : ℝ) / R.D := by
      rw [Flag.proj, Flag.proj, Flag.inner_proj_polar]
      rw [← Flag.proj, ← Flag.proj, ← Flag.proj, hwsum, hw2, hwh]
      have : (2 * (q : ℝ)) = adjN R (p 0 + c 0) (p 1 + c 1) (p 2 + c 2) - adjN R (p 0) (p 1) (p 2) - N := by
        exact_mod_cast hq
      field_simp
      linarith
    have hA : R.wn.getD (↑j) 0 = adjN R (p 0) (p 1) (p 2) := ewn j
    rw [hA] at hd2
    have hw3 : ‖Flag.proj hs 3 (Flag.emb (Pi.single j 1))‖ ^ 2 =
        ((adjN R (p 0) (p 1) (p 2) : ℝ) * N - (q : ℝ) ^ 2) / (R.D * N) := by
      rw [Flag.norm_proj_succ_sq hs 2 _ hg, hw2, hinn, hwh]
      field_simp
    have hdz : Flag.dZ (x j) - 1 / 5 = ((5 * d - P40 : ℤ) : ℝ) / (5 * 2 ^ 40) := by
      rw [hxj, show ((2 : ℝ) ^ 40) = ((2 ^ 40 : ℕ) : ℝ) by norm_num, Flag.dZ_intdiv _ _ (by norm_num)]
      simp only [d, P40]; push_cast; ring
    rw [hsingle, show (Flag.Lsp hs 3)ᗮ.starProjection (Flag.emb (Pi.single j 1)) =
      Flag.proj hs 3 (Flag.emb (Pi.single j 1)) from rfl, hdz]
    have ha0 : (0 : ℝ) ≤ ((5 * d - P40 : ℤ) : ℝ) := by exact_mod_cast (by omega : (0 : ℤ) ≤ 5 * d - P40)
    have hle : ((25 * P40 * P40 * (adjN R (p 0) (p 1) (p 2) * N - q * q) : ℤ) : ℝ) ≤
        ((3 * N * N * (5 * d - P40) * (5 * d - P40) : ℤ) : ℝ) := by exact_mod_cast hd2
    have ha : ((5 * d - P40 : ℤ) : ℝ) = 5 * d - 2 ^ 40 := by push_cast; rw [P40_real]
    rw [ha] at ha0 ⊢
    push_cast at hle
    rw [P40_real] at hle
    apply (pow_le_pow_iff_left₀ (by positivity) (div_nonneg ha0 (by positivity)) two_ne_zero).1
    rw [mul_pow, Real.sq_sqrt (by positivity), hw3, div_pow, div_mul_div_comm,
      div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hle hRDr.le]
  · rw [Real.sq_sqrt (by positivity), show Finset.Ico 3 (5 - 1) = {3} by decide, Finset.sum_singleton]
    rw [show (2 : ℕ) + 1 = 3 from rfl] at hkz
    have e1 : 1 / (4 * Flag.mm hs 3) ≤ 1 / (3 * Flag.mm hs 2) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    rw [hm2, show (1 : ℝ) / (3 * (N / R.D)) = R.D / (3 * N) by field_simp] at e1
    exact e1

end Gen5

#print axioms Gen5.dead_rep
#print axioms Gen5.Flag.norm_proj_succ_sq
#print axioms Gen5.qj_polar
#print axioms Gen5.quad_adjN
