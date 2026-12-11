import LRSpectrumFull.Sext6.Gen5.Alive

/-!
# Gen5: the ball clauses of `keepI` (Lemma 14.2 and (S)) for flags through a certified rep (2026-12-10)
-/

namespace Gen5.Flag

open RealInnerProductSpace Matrix

variable {n : ℕ}

/-- squared length of the projection of an integer vector onto the row space, in integers -/
theorem norm_proj_int {d : ℕ} (Bz : Matrix (Fin d) (Fin n) ℤ) (K : Submodule ℝ (E n))
    (hspan : Submodule.span ℝ (Set.range fun i => tl ((Bz.map (Int.cast : ℤ → ℝ)) i)) = K)
    (hD : 0 < (Bz * Bzᵀ).det) (y : Fin n → ℤ) :
    ‖K.starProjection (tl fun i => (y i : ℝ))‖ ^ 2 =
      (((Bz *ᵥ y) ⬝ᵥ ((Bz * Bzᵀ).adjugate *ᵥ (Bz *ᵥ y)) : ℤ) : ℝ) / ((Bz * Bzᵀ).det : ℝ) := by
  set B : Matrix (Fin d) (Fin n) ℝ := Bz.map (Int.cast : ℤ → ℝ)
  have hBG : B * Bᵀ = (Bz * Bzᵀ).map (Int.cast : ℤ → ℝ) := by
    ext i j; simp [B, mul_apply, transpose_apply]
  have hdet : (B * Bᵀ).det = ((Bz * Bzᵀ).det : ℝ) := by
    rw [hBG]; exact (RingHom.map_det (Int.castRingHom ℝ) _).symm
  have hadj : (B * Bᵀ).adjugate = (Bz * Bzᵀ).adjugate.map (Int.cast : ℤ → ℝ) := by
    rw [hBG]; exact (RingHom.map_adjugate (Int.castRingHom ℝ) _).symm
  have hGu : IsUnit (B * Bᵀ).det := by
    rw [hdet]; exact isUnit_iff_ne_zero.2 (by exact_mod_cast hD.ne')
  rw [proj_rows B K hspan hGu, norm_sq_tl, proj_sq B hGu, bilin_adj _ hGu, hadj, hdet]
  congr 1
  simp [B, mulVec, dotProduct]

end Gen5.Flag

namespace Gen5

open Matrix RealInnerProductSpace

theorem rmax_mem : ∀ (bs : List Ball) (a : Int),
    bs.foldl (fun m bl => max m bl.r) a = a ∨ ∃ bl ∈ bs, bs.foldl (fun m bl => max m bl.r) a = bl.r
  | [], a => Or.inl rfl
  | b :: bs, a => by
    rcases rmax_mem bs (max a b.r) with h | ⟨bl, hbl, h⟩
    · simp only [List.foldl_cons, h]
      rcases max_choice a b.r with h' | h'
      · exact Or.inl h'
      · exact Or.inr ⟨b, List.mem_cons_self .., h'⟩
    · exact Or.inr ⟨bl, List.mem_cons_of_mem _ hbl, by simpa using h⟩

/-- rep facts in matrix form -/
theorem rep_core (R : Rep) (hR : repDataOK R = true) (v : Fin 5 → ℤ) (hs : ℕ → Fin 5 → ℤ)
    (hF : Flag.IsFlag v hs) (h0 : hs 0 = V5 R.h1) (h1 : hs 1 = V5 R.h2) :
    Submodule.span ℝ (Set.range fun i => Flag.tl (((M3 R.b).map (Int.cast : ℤ → ℝ)) i)) = (Flag.Lsp hs 2)ᗮ ∧
    (M3 R.b * (M3 R.b)ᵀ).det = R.D ∧
    (∀ y : Fin 5 → ℤ, (M3 R.b *ᵥ y) ⬝ᵥ ((M3 R.b * (M3 R.b)ᵀ).adjugate *ᵥ (M3 R.b *ᵥ y)) =
      adjN R ((M3 R.b *ᵥ y) 0) ((M3 R.b *ᵥ y) 1) ((M3 R.b *ᵥ y) 2)) ∧
    (∀ j : Fin 5, R.wn.getD j 0 = adjN R (M3 R.b 0 j) (M3 R.b 1 j) (M3 R.b 2 j)) := by
  simp only [repDataOK, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true] at hR
  have lh1 : R.h1.length = 5 := by tauto
  have lh2 : R.h2.length = 5 := by tauto
  have lb : R.b.length = 3 := by tauto
  have lrow : ∀ x ∈ R.b, x.length = 5 := hR.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
  have hort : ∀ x ∈ R.b, dot x R.h1 = 0 ∧ dot x R.h2 = 0 := hR.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
  have eh1 : dot R.e R.h1 = 0 := by tauto
  have he5 : R.e.length = 5 := by tauto
  have eh2 : dot R.e R.h2 = 1 := by tauto
  have hg : R.g = flat (gram R.b) := by tauto
  have hadj : R.adj = adj3 R.g := by tauto
  have hDdef : R.D = det3 R.g := by tauto
  have hD : 0 < R.D := by tauto
  have hDmdef : R.Dm = det4 (flat (gram (R.b ++ [R.e]))) := by tauto
  have hDm : 0 < R.Dm := by tauto
  have hab : R.ab = matVec (rows3 R.adj) (matVec R.b R.e) := by tauto
  obtain ⟨r0, r1, r2, hb⟩ := List.length_eq_three.1 lb
  have l0 : r0.length = 5 := lrow r0 (by simp [hb])
  have l1 : r1.length = 5 := lrow r1 (by simp [hb])
  have l2 : r2.length = 5 := lrow r2 (by simp [hb])
  have o0 := hort r0 (by simp [hb])
  have o1 := hort r1 (by simp [hb])
  have o2 := hort r2 (by simp [hb])
  set Bz := M3 R.b with hBz
  have hrow : ∀ i : Fin 3, (fun j => Bz i j) = V5 (R.b.getD i []) := fun i => rfl
  -- Gram entries
  have hGe : ∀ i j : Fin 3, (Bz * Bzᵀ) i j = dot (R.b.getD i []) (R.b.getD j []) := by
    intro i j
    have lj : (R.b.getD j []).length = 5 := by
      fin_cases j <;> simp [hb, l0, l1, l2]
    rw [dot_V5 _ _ lj, mul_apply]; rfl
  have c10 : dot r1 r0 = dot r0 r1 := dot_comm _ _
  have c20 : dot r2 r0 = dot r0 r2 := dot_comm _ _
  have c21 : dot r2 r1 = dot r1 r2 := dot_comm _ _
  have hG3 : Bz * Bzᵀ = !![dot r0 r0, dot r0 r1, dot r0 r2; dot r0 r1, dot r1 r1, dot r1 r2;
      dot r0 r2, dot r1 r2, dot r2 r2] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [hGe, hb, c10, c20, c21]
  have hgl : R.g = [dot r0 r0, dot r0 r1, dot r0 r2, dot r0 r1, dot r1 r1, dot r1 r2,
      dot r0 r2, dot r1 r2, dot r2 r2] := by
    rw [hg, hb]; simp [gram, flat, c10, c20, c21]
  have eD : (Bz * Bzᵀ).det = R.D := by
    rw [hG3, det_fin_three, hDdef, hgl]; simp [det3]; ring
  have hβ : Bz *ᵥ V5 R.e = ![dot r0 R.e, dot r1 R.e, dot r2 R.e] := by
    ext i; fin_cases i <;> simp [mulVec, ← dot_V5 _ _ he5, hrow, hb] <;> rfl
  -- the flag hypotheses of `rplus_link_int`
  have hGu : IsUnit ((Bz.map (Int.cast : ℤ → ℝ)) * (Bz.map (Int.cast : ℤ → ℝ))ᵀ).det := by
    have : (Bz.map (Int.cast : ℤ → ℝ)) * (Bz.map (Int.cast : ℤ → ℝ))ᵀ = (Bz * Bzᵀ).map (Int.cast : ℤ → ℝ) := by
      ext i j; simp [mul_apply, transpose_apply]
    rw [this, show ((Bz * Bzᵀ).map (Int.cast : ℤ → ℝ)) = (Int.castRingHom ℝ).mapMatrix (Bz * Bzᵀ) from rfl,
      ← RingHom.map_det, eD]
    exact isUnit_iff_ne_zero.2 (by simp; exact hD.ne')
  have hspan := Flag.rows_span v hs hF 1 (by norm_num) (d := 3) (by norm_num) _ hGu (by
    intro i j hj
    rw [Flag.emb_eq, Flag.inner_tl]
    have hji : j = 0 ∨ j = 1 := by omega
    have hrowi : (fun k => ((Bz.map (Int.cast : ℤ → ℝ)) i k)) = fun k => ((V5 (R.b.getD i []) k : ℤ) : ℝ) := rfl
    have hli : (R.b.getD i []) ∈ R.b := by
      fin_cases i <;> simp [hb]
    rcases hji with rfl | rfl
    · rw [h0]
      have := (hort _ hli).1
      rw [dot_V5 _ _ lh1] at this
      simp only [dotProduct, map_apply] at this ⊢
      exact_mod_cast this
    · rw [h1]
      have := (hort _ hli).2
      rw [dot_V5 _ _ lh2] at this
      simp only [dotProduct, map_apply] at this ⊢
      exact_mod_cast this)
  have E1 : (Bz * Bzᵀ).adjugate = !![dot r1 r1 * dot r2 r2 - dot r1 r2 * dot r1 r2,
      -(dot r0 r1 * dot r2 r2 - dot r0 r2 * dot r1 r2), dot r0 r1 * dot r1 r2 - dot r0 r2 * dot r1 r1;
      -(dot r0 r1 * dot r2 r2 - dot r1 r2 * dot r0 r2), dot r0 r0 * dot r2 r2 - dot r0 r2 * dot r0 r2,
      -(dot r0 r0 * dot r1 r2 - dot r0 r2 * dot r0 r1);
      dot r0 r1 * dot r1 r2 - dot r1 r1 * dot r0 r2, -(dot r0 r0 * dot r1 r2 - dot r0 r1 * dot r0 r2),
      dot r0 r0 * dot r1 r1 - dot r0 r1 * dot r0 r1] := by
    rw [hG3, adjugate_fin_three]; ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring
  have hwn : R.wn = wnOf R.b R.adj 5 := by tauto
  refine ⟨hspan, eD, fun y => ?_, fun j => ?_⟩
  · rw [E1]; simp [adjN, hadj, hgl, adj3, dotProduct, mulVec, Fin.sum_univ_three]; ring
  · rw [hwn]
    fin_cases j <;>
      simp [wnOf, quad, matVec, col, dot, hb, hadj, hgl, adj3, adjN, Bz, M3, List.getD, List.range_succ] <;> ring

theorem P40_real : ((P40 : ℤ) : ℝ) = 2 ^ 40 := by norm_num [P40]
theorem P60_real : ((P60 : ℤ) : ℝ) = 2 ^ 60 := by norm_num [P60]
theorem P20_real : ((P20 : ℤ) : ℝ) = 2 ^ 20 := by norm_num [P20]

/-- **The point of a ball.** For a ball `bl` passing `ballOK`, the centre `x = tB / 2⁴⁰` lies in `L₂ᗮ`, is alive
with radius `ρ = r / 2³⁰` and threshold `1/5`, and `⟪h₃, x⟫ = (c·t)/2⁴⁰`. -/
theorem ball_point (R : Rep) (hR : repDataOK R = true) (v : Fin 5 → ℤ) (hs : ℕ → Fin 5 → ℤ)
    (hF : Flag.IsFlag v hs) (h0 : hs 0 = V5 R.h1) (h1 : hs 1 = V5 R.h2) (bl : Ball)
    (hb : ballOK R.b R.D R.wn bl = true) :
    ∃ x : Flag.E 5, x ∈ (Flag.Lsp hs 2)ᗮ ∧ 0 ≤ (bl.r : ℝ) / 2 ^ 30 ∧
      (∀ j : Fin 5, (bl.r : ℝ) / 2 ^ 30 *
        ‖(Flag.Lsp hs 2)ᗮ.starProjection (EuclideanSpace.single j (1 : ℝ))‖ ≤ Flag.dZ (x j) - 1 / 5) ∧
      ⟪Flag.emb (hs 2), x⟫ = (((M3 R.b *ᵥ hs 2) 0 * bl.t.getD 0 0 + (M3 R.b *ᵥ hs 2) 1 * bl.t.getD 1 0 +
        (M3 R.b *ᵥ hs 2) 2 * bl.t.getD 2 0 : ℤ) : ℝ) / 2 ^ 40 := by
  obtain ⟨hspan, eD, eN, ewn⟩ := rep_core R hR v hs hF h0 h1
  have hRD : 0 < R.D := by
    simp only [repDataOK, Bool.and_eq_true, decide_eq_true_eq] at hR; tauto
  have lb : R.b.length = 3 := by
    simp only [repDataOK, Bool.and_eq_true, beq_iff_eq] at hR; tauto
  simp only [ballOK, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true, List.mem_range,
    forceI_eq] at hb
  obtain ⟨⟨⟨hr0, hlt⟩, _⟩, hj⟩ := hb
  rw [lb] at hlt
  obtain ⟨t0, t1, t2, ht⟩ := List.length_eq_three.1 hlt
  obtain ⟨r0, r1, r2, hbb⟩ := List.length_eq_three.1 lb
  set Bz := M3 R.b
  set B : Matrix (Fin 3) (Fin 5) ℝ := Bz.map (Int.cast : ℤ → ℝ)
  set tv : Fin 3 → ℝ := ![(t0 : ℝ), t1, t2]
  set x : Flag.E 5 := (1 / 2 ^ 40 : ℝ) • Flag.tl (Bᵀ *ᵥ tv)
  have hxo : x ∈ (Flag.Lsp hs 2)ᗮ := by
    refine Submodule.smul_mem _ _ ?_
    rw [Flag.tl_mulVec_transpose, ← hspan]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hcol : ∀ j : Fin 5, dot bl.t (col R.b j) = t0 * Bz 0 j + t1 * Bz 1 j + t2 * Bz 2 j := by
    intro j; simp [ht, hbb, col, dot, Bz, M3]; ring
  have hxj : ∀ j : Fin 5, x j = ((dot bl.t (col R.b j) : ℤ) : ℝ) / 2 ^ 40 := by
    intro j
    rw [hcol]
    simp [x, Flag.tl, B, tv, mulVec, dotProduct, Fin.sum_univ_three, transpose_apply]
    ring
  have hRDr : (0 : ℝ) < R.D := by exact_mod_cast hRD
  refine ⟨x, hxo, by positivity, fun j => ?_, ?_⟩
  · obtain ⟨ha, hle⟩ := hj j j.2
    set a := 5 * dist (dot bl.t (col R.b ↑j)) P40 - P40
    -- the weight
    have hw : ‖(Flag.Lsp hs 2)ᗮ.starProjection (EuclideanSpace.single j (1 : ℝ))‖ ^ 2 =
        (R.wn.getD j 0 : ℝ) / R.D := by
      have e : EuclideanSpace.single j (1 : ℝ) = Flag.tl fun i => (((Pi.single j 1 : Fin 5 → ℤ) i : ℤ) : ℝ) := by
        ext i; simp [Flag.tl, EuclideanSpace.single, Pi.single_apply]
      rw [e, Flag.norm_proj_int Bz _ hspan (by rw [eD]; exact hRD), eN, eD, ewn]
      simp [mulVec_single_one, transpose_apply]
    have hdz : Flag.dZ (x j) - 1 / 5 = (a : ℝ) / (5 * 2 ^ 40) := by
      rw [hxj, show ((2 : ℝ) ^ 40) = ((2 ^ 40 : ℕ) : ℝ) by norm_num,
        Flag.dZ_intdiv _ _ (by norm_num)]
      simp only [a, P40]; push_cast; ring
    rw [hdz]
    have hapos : (0 : ℝ) < a := by exact_mod_cast ha
    have hle' : (bl.r : ℝ) * bl.r * 25 * 2 ^ 20 * R.wn.getD j 0 ≤ (a : ℝ) * a * R.D := by
      have := hle; rw [← P20_real]; exact_mod_cast this
    apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (two_ne_zero)).1
    rw [mul_pow, hw]
    rw [div_pow, div_pow, mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  · rw [Flag.inner_emb_apply]
    simp only [x, PiLp.smul_apply, Flag.tl, smul_eq_mul, B, tv, mulVec, dotProduct, Fin.sum_univ_three,
      transpose_apply, map_apply]
    simp [ht, Fin.sum_univ_five, Bz]
    push_cast
    ring

/-- `m₃ = N / D` for the depth-3 class -/
theorem mm2_rep (R : Rep) (hR : repDataOK R = true) (v : Fin 5 → ℤ) (hs : ℕ → Fin 5 → ℤ)
    (hF : Flag.IsFlag v hs) (h0 : hs 0 = V5 R.h1) (h1 : hs 1 = V5 R.h2) :
    Flag.mm hs 2 = (adjN R ((M3 R.b *ᵥ hs 2) 0) ((M3 R.b *ᵥ hs 2) 1) ((M3 R.b *ᵥ hs 2) 2) : ℝ) / R.D := by
  obtain ⟨hspan, eD, eN, -⟩ := rep_core R hR v hs hF h0 h1
  have hRD : 0 < R.D := by
    simp only [repDataOK, Bool.and_eq_true, decide_eq_true_eq] at hR; tauto
  rw [Flag.mm, Flag.proj, Flag.emb_eq, Flag.norm_proj_int (M3 R.b) _ hspan (by rw [eD]; exact hRD), eN, eD]

/-- **Ball clauses of `keepI` (Lemma 14.2 and (S)).** For a non-lonely `v ≠ 0` with a flag through a certified
rep, the depth-3 class passes the ellipsoid clause and (S) for every ball. -/
theorem ball_rep (R : Rep) (hT : checkTop R = true) (v : Fin 5 → ℤ) (hv : v ≠ 0) (hs : ℕ → Fin 5 → ℤ)
    (hF : Flag.IsFlag v hs) (h0 : hs 0 = V5 R.h1) (h1 : hs 1 = V5 R.h2)
    (hNL : ¬ ∃ t : ℝ, ∀ j, (1 : ℝ) / 5 ≤ Flag.dZ ((v j : ℝ) * t)) :
    36 * rmaxOf R.balls * rmaxOf R.balls *
        adjN R ((M3 R.b *ᵥ hs 2) 0) ((M3 R.b *ᵥ hs 2) 1) ((M3 R.b *ᵥ hs 2) 2) < 21 * R.D * P60 ∧
      ∀ bl ∈ R.balls, sI R (adjN R ((M3 R.b *ᵥ hs 2) 0) ((M3 R.b *ᵥ hs 2) 1) ((M3 R.b *ᵥ hs 2) 2))
        ((M3 R.b *ᵥ hs 2) 0) ((M3 R.b *ᵥ hs 2) 1) ((M3 R.b *ᵥ hs 2) 2) bl := by
  have hT' := hT
  simp only [checkTop, Bool.and_eq_true] at hT'
  have hR : repDataOK R = true := hT'.1.1.1
  have hballs : ∀ bl ∈ R.balls, ballOK R.b R.D R.wn bl = true := List.all_eq_true.1 hT'.1.1.2
  have hrpos : 0 < rmaxOf R.balls := of_decide_eq_true hT'.1.2
  have hRD : 0 < R.D := by
    simp only [repDataOK, Bool.and_eq_true, decide_eq_true_eq] at hR; tauto
  have hRDr : (0 : ℝ) < R.D := by exact_mod_cast hRD
  set c := M3 R.b *ᵥ hs 2
  set N := adjN R (c 0) (c 1) (c 2)
  have hm2 := mm2_rep R hR v hs hF h0 h1
  have hmpos := Flag.mm_pos v hs hF 2 (by norm_num)
  have hkz := Flag.kz_step v hs hF 2 (by norm_num)
  have hNr : (0 : ℝ) < N := by
    rw [hm2] at hmpos; exact (div_pos_iff_of_pos_right hRDr).1 hmpos
  constructor
  · by_contra hcon
    push_neg at hcon
    obtain ⟨bl, hbl, hblr⟩ : ∃ bl ∈ R.balls, rmaxOf R.balls = bl.r := by
      rcases rmax_mem R.balls 0 with h | h
      · exfalso; rw [rmaxOf] at hrpos; omega
      · exact h
    obtain ⟨x, hxo, hρ, hball, -⟩ := ball_point R hR v hs hF h0 h1 bl (hballs bl hbl)
    apply hNL
    refine Flag.alive_lonely v hv hs hF 2 (by norm_num) x (fun i hi => ⟨0, by
      rw [Int.cast_zero]
      exact Submodule.inner_right_of_mem_orthogonal (Flag.mem_Lsp_of_lt hs hi) hxo⟩) _ _ hρ hball ?_
    have hc : (21 : ℝ) * R.D * 2 ^ 60 ≤ 36 * bl.r * bl.r * N := by
      rw [← hblr, ← P60_real]; exact_mod_cast hcon
    simp only [show (5 : ℕ) - 1 = 4 from rfl, Finset.sum_Ico_succ_top (show 2 ≤ 3 by norm_num),
      Finset.Ico_self, Finset.sum_empty, zero_add, Nat.Ico_succ_singleton, Finset.sum_singleton]
    rw [show (2 : ℕ) + 1 = 3 from rfl] at hkz
    have e1 : 1 / (4 * Flag.mm hs 3) ≤ 1 / (3 * Flag.mm hs 2) := by
      apply one_div_le_one_div_of_le (by positivity); linarith
    have e2 : 1 / (4 * Flag.mm hs 2) + 1 / (3 * Flag.mm hs 2) ≤ ((bl.r : ℝ) / 2 ^ 30) ^ 2 := by
      rw [hm2, div_pow]
      rw [show (1 : ℝ) / (4 * (N / R.D)) + 1 / (3 * (N / R.D)) = 7 * R.D / (12 * N) by field_simp; ring]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    linarith
  · intro bl hbl
    unfold sI
    by_contra hcon
    push_neg at hcon
    obtain ⟨x, hxo, hρ, hball, hs2⟩ := ball_point R hR v hs hF h0 h1 bl (hballs bl hbl)
    apply hNL
    refine Flag.alive_lonely_S v hv hs hF 2 (by norm_num) x (fun i hi => ⟨0, by
      rw [Int.cast_zero]
      exact Submodule.inner_right_of_mem_orthogonal (Flag.mem_Lsp_of_lt hs hi) hxo⟩) _ _ hρ hball ?_
    set T := c 0 * bl.t.getD 0 0 + c 1 * bl.t.getD 1 0 + c 2 * bl.t.getD 2 0
    set u := (dist T P40 + 1023) / 1024
    have hd0 : 0 ≤ dist T P40 := (two_dist_le T P40 (by norm_num [P40])).1
    have hdu : dist T P40 ≤ 1024 * u := by simp only [u]; omega
    have hdz : Flag.dZ ⟪Flag.emb (hs 2), x⟫ = (dist T P40 : ℝ) / 2 ^ 40 := by
      rw [hs2, show ((2 : ℝ) ^ 40) = ((2 ^ 40 : ℕ) : ℝ) by norm_num, Flag.dZ_intdiv _ _ (by norm_num)]
      norm_num [P40]
    have hdz2 : Flag.dZ ⟪Flag.emb (hs 2), x⟫ ^ 2 ≤ ((u : ℝ) / 2 ^ 30) ^ 2 := by
      rw [hdz]
      apply pow_le_pow_left₀ (by positivity)
      have : (dist T P40 : ℝ) ≤ 1024 * u := by exact_mod_cast hdu
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
    have hc0 : ((R.D * P60 + 3 * (u * u * R.D) : ℤ) : ℝ) ≤ ((3 * (bl.r * bl.r) * N : ℤ) : ℝ) := by
      exact_mod_cast hcon
    have hc : (R.D : ℝ) * 2 ^ 60 + 3 * (u * u * R.D) ≤ 3 * (bl.r * bl.r * N) := by
      push_cast at hc0; rw [P60_real] at hc0; linarith
    simp only [show (5 : ℕ) - 1 = 4 from rfl, show (2 : ℕ) + 1 = 3 from rfl,
      Finset.sum_Ico_succ_top (show 3 ≤ 3 by norm_num), Finset.Ico_self, Finset.sum_empty, zero_add]
    rw [show (2 : ℕ) + 1 = 3 from rfl] at hkz
    have e1 : 1 / (4 * Flag.mm hs 3) ≤ 1 / (3 * Flag.mm hs 2) := by
      apply one_div_le_one_div_of_le (by positivity); linarith
    have e3 : Flag.dZ ⟪Flag.emb (hs 2), x⟫ ^ 2 / Flag.mm hs 2 ≤ ((u : ℝ) / 2 ^ 30) ^ 2 / Flag.mm hs 2 :=
      div_le_div_of_nonneg_right hdz2 hmpos.le
    have e2 : ((u : ℝ) / 2 ^ 30) ^ 2 / Flag.mm hs 2 + 1 / (3 * Flag.mm hs 2) ≤ ((bl.r : ℝ) / 2 ^ 30) ^ 2 := by
      rw [hm2, div_pow, div_pow]
      rw [show ((u : ℝ) ^ 2 / (2 ^ 30) ^ 2) / (N / R.D) + 1 / (3 * (N / R.D)) =
        (3 * u ^ 2 * R.D + 2 ^ 60 * R.D) / (3 * 2 ^ 60 * N) by field_simp]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    linarith

end Gen5
