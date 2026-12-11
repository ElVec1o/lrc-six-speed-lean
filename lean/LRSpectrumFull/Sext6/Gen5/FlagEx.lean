import LRSpectrumFull.Sext6.Gen5.Ball5
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Data.Real.StarOrdered

/-!
# Gen5: existence of flags (generic `n`)   (2026-12-10)

`flag_exists : v ≠ 0 → ∃ hs, IsFlag v hs` (for `n ≥ 1`). Greedy construction: at step `k` pick `u ∈ L(v)` outside
`L_k` minimising `|π_k u|²`; the minimum exists because `D_k |π_k u|²` is an integer (`D_k` = Gram determinant of
`h₁ … h_k`); minimality gives saturation (`L(v) ∩ L_{k+1} = ℤh₁ + … + ℤh_{k+1}`).
-/

namespace Gen5.Flag

open RealInnerProductSpace Matrix

variable {n : ℕ}

/-- a flag up to depth `k` -/
structure PreFlag (v : Fin n → ℤ) (hs : ℕ → Fin n → ℤ) (k : ℕ) : Prop where
  mem : ∀ i, i < k → hs i ∈ Lrel v
  indep : LinearIndependent ℝ (fun i : Fin k => emb (hs i))
  sat : ∀ h ∈ Lrel v, emb h ∈ Lsp hs k → ∃ c : Fin k → ℤ, h = ∑ i, c i • hs i
  short : ∀ i, i < k → ∀ h ∈ Lrel v, proj hs i (emb h) ≠ 0 →
    ‖proj hs i (emb (hs i))‖ ^ 2 ≤ ‖proj hs i (emb h)‖ ^ 2

/-! ### dimension facts -/

theorem emb_ne_zero (v : Fin n → ℤ) (hv : v ≠ 0) : emb v ≠ 0 := by
  intro h; apply hv; funext i
  have := congrArg (fun x : E n => x i) h
  simpa [emb] using this

theorem mem_vperp (v h : Fin n → ℤ) (hh : h ∈ Lrel v) : emb h ∈ (ℝ ∙ emb v)ᗮ := by
  rw [Submodule.mem_orthogonal_singleton_iff_inner_right, real_inner_comm, inner_emb]
  simp only [Lrel, Set.mem_setOf_eq] at hh
  rw [hh]; simp

theorem Lsp_le_vperp (v : Fin n → ℤ) (hs : ℕ → Fin n → ℤ) (k : ℕ) (hm : ∀ i, i < k → hs i ∈ Lrel v) :
    Lsp hs k ≤ (ℝ ∙ emb v)ᗮ := by
  rw [Lsp, Submodule.span_le]
  intro x hx
  simp only [Finset.coe_image, Finset.coe_range, Set.mem_image, Set.mem_Iio] at hx
  obtain ⟨i, hi, rfl⟩ := hx
  exact mem_vperp v _ (hm i hi)

/-- the relations span `v^⊥` over `ℝ` -/
theorem vperp_le (v : Fin n → ℤ) (hv : v ≠ 0) (K : Submodule ℝ (E n))
    (hK : ∀ h ∈ Lrel v, emb h ∈ K) : (ℝ ∙ emb v)ᗮ ≤ K := by
  classical
  obtain ⟨i0, hi0⟩ : ∃ i0, v i0 ≠ 0 := by
    by_contra h; push_neg at h; exact hv (funext h)
  have hv0 : (v i0 : ℝ) ≠ 0 := by exact_mod_cast hi0
  intro y hy
  rw [Submodule.mem_orthogonal_singleton_iff_inner_right, real_inner_comm] at hy
  -- `w_j = v_{i0} e_j - v_j e_{i0}` are relations
  set w : Fin n → Fin n → ℤ := fun j i => (if i = j then v i0 else 0) - (if i = i0 then v j else 0)
  have hw : ∀ j, w j ∈ Lrel v := by
    intro j
    simp only [w, Lrel, Set.mem_setOf_eq, sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, if_true]
    ring
  have hy' : ∑ j, y j * (v j : ℝ) = 0 := by
    rw [← hy, emb_eq, real_inner_comm]
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp [tl]
  have e : y = ∑ j, (y j / v i0) • emb (w j) := by
    ext i
    simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, emb, w, smul_eq_mul,
      Int.cast_sub, Int.cast_ite, Int.cast_zero, mul_sub, Finset.sum_sub_distrib]
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    by_cases hi : i = i0
    · subst hi
      simp only [if_true]
      rw [div_mul_cancel₀ _ hv0]
      have : ∑ j, y j / v i * (v j : ℝ) = 0 := by
        have e : ∑ j, y j / v i * (v j : ℝ) = (∑ j, y j * (v j : ℝ)) / v i := by
          rw [Finset.sum_div]; exact Finset.sum_congr rfl fun j _ => by ring
        rw [e, hy', zero_div]
      rw [this, sub_zero]
    · simp only [hi, if_false, Finset.sum_const_zero, sub_zero]
      rw [div_mul_cancel₀ _ hv0]
  rw [e]
  exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hK _ (hw j))

theorem finrank_Lsp (hs : ℕ → Fin n → ℤ) (k : ℕ) (hli : LinearIndependent ℝ (fun i : Fin k => emb (hs i))) :
    Module.finrank ℝ (Lsp hs k) = k := by
  rw [Lsp_eq, finrank_span_eq_card hli, Fintype.card_fin]

theorem finrank_vperp (v : Fin n → ℤ) (hv : v ≠ 0) : Module.finrank ℝ (ℝ ∙ emb v)ᗮ = n - 1 := by
  have h := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ emb v)
  rw [finrank_span_singleton (emb_ne_zero v hv), finrank_euclideanSpace, Fintype.card_fin] at h
  omega

/-! ### integrality of `D_k |π_k h|²` -/

theorem Lsp_zero (hs : ℕ → Fin n → ℤ) : Lsp hs 0 = ⊥ := by simp [Lsp]

theorem proj_integral (hs : ℕ → Fin n → ℤ) (k : ℕ) (hli : LinearIndependent ℝ (fun i : Fin k => emb (hs i))) :
    ∃ D : ℤ, 0 < D ∧ ∀ h : Fin n → ℤ, ∃ z : ℤ, (D : ℝ) * ‖proj hs k (emb h)‖ ^ 2 = z := by
  classical
  set H : Matrix (Fin k) (Fin n) ℤ := fun i j => hs i j
  have hrows : (fun i => tl ((H.map (Int.cast : ℤ → ℝ)) i)) = fun i : Fin k => emb (hs i) := by
    funext i; rfl
  have hspan : Submodule.span ℝ (Set.range fun i => tl ((H.map (Int.cast : ℤ → ℝ)) i)) = Lsp hs k := by
    rw [hrows, Lsp_eq]
  -- the Gram determinant is positive
  have hD : 0 < (H * Hᵀ).det := by
    have hinj : Function.Injective (H.map (Int.cast : ℤ → ℝ)).vecMul := by
      intro a b hab
      have h0 : ∑ i, (a - b) i • emb (hs i) = 0 := by
        ext j
        have := congrFun hab j
        simp only [vecMul, dotProduct, map_apply] at this
        simp only [vecMul, dotProduct, map_apply, H] at this
        simp [emb, Finset.sum_apply, sub_mul, Finset.sum_sub_distrib]
        linarith
      have := Fintype.linearIndependent_iff.1 hli _ h0
      funext i; exact sub_eq_zero.1 (this i)
    have hpd := Matrix.PosDef.mul_conjTranspose_self _ hinj
    have hdet := hpd.det_pos
    have e : (H.map (Int.cast : ℤ → ℝ)) * (H.map (Int.cast : ℤ → ℝ))ᴴ = (H * Hᵀ).map (Int.cast : ℤ → ℝ) := by
      ext i j; simp [mul_apply, conjTranspose_apply, transpose_apply]
    rw [e, show ((H * Hᵀ).map (Int.cast : ℤ → ℝ)) = (Int.castRingHom ℝ).mapMatrix (H * Hᵀ) from rfl,
      ← RingHom.map_det] at hdet
    simpa using hdet
  refine ⟨(H * Hᵀ).det, hD, fun h => ⟨(H * Hᵀ).det * (∑ i, h i * h i) -
      (H *ᵥ h) ⬝ᵥ ((H * Hᵀ).adjugate *ᵥ (H *ᵥ h)), ?_⟩⟩
  have hpy : ‖emb h‖ ^ 2 = ‖(Lsp hs k).starProjection (emb h)‖ ^ 2 + ‖proj hs k (emb h)‖ ^ 2 := by
    have hsum := Submodule.starProjection_add_starProjection_orthogonal (K := Lsp hs k) (emb h)
    have horth : ⟪(Lsp hs k).starProjection (emb h), (Lsp hs k)ᗮ.starProjection (emb h)⟫ = 0 :=
      Submodule.inner_right_of_mem_orthogonal (Submodule.starProjection_apply_mem _ _) (proj_mem hs k _)
    conv_lhs => rw [← hsum]
    rw [@norm_add_sq_real, horth]; simp [proj]
  have hP := norm_proj_int H (Lsp hs k) hspan hD h
  rw [← emb_eq] at hP
  have hn : ‖emb h‖ ^ 2 = ((∑ i, h i * h i : ℤ) : ℝ) := by
    rw [← real_inner_self_eq_norm_sq, inner_emb]
  have hDr : ((H * Hᵀ).det : ℝ) ≠ 0 := by exact_mod_cast hD.ne'
  have : ‖proj hs k (emb h)‖ ^ 2 = ((∑ i, h i * h i : ℤ) : ℝ) -
      (((H *ᵥ h) ⬝ᵥ ((H * Hᵀ).adjugate *ᵥ (H *ᵥ h)) : ℤ) : ℝ) / ((H * Hᵀ).det : ℝ) := by
    rw [← hn, ← hP]; linarith
  rw [this, Int.cast_sub, Int.cast_mul, mul_sub, mul_div_cancel₀ _ hDr]

/-! ### the greedy step -/

theorem not_mem_Lsp_of_proj (hs : ℕ → Fin n → ℤ) (k : ℕ) (x : E n) (hx : proj hs k x ≠ 0) :
    x ∉ Lsp hs k := by
  intro hm; apply hx
  exact Submodule.starProjection_orthogonal_apply_eq_zero hm

theorem Lsp_update (hs : ℕ → Fin n → ℤ) (k : ℕ) (u : Fin n → ℤ) (i : ℕ) (hi : i ≤ k) :
    Lsp (fun j => if j = k then u else hs j) i = Lsp hs i := by
  simp only [Lsp]
  congr 2
  apply Finset.image_congr
  intro j hj
  simp only [Finset.coe_range, Set.mem_Iio] at hj
  simp [show j ≠ k by omega]

theorem proj_update (hs : ℕ → Fin n → ℤ) (k : ℕ) (u : Fin n → ℤ) (i : ℕ) (hi : i ≤ k) (x : E n) :
    proj (fun j => if j = k then u else hs j) i x = proj hs i x := by
  simp only [proj, Lsp_update hs k u i hi]

theorem preflag_step (v : Fin n → ℤ) (hv : v ≠ 0) (hs : ℕ → Fin n → ℤ) (k : ℕ) (hk : k < n - 1)
    (hP : PreFlag v hs k) : ∃ hs', PreFlag v hs' (k + 1) := by
  classical
  -- some relation leaves `L_k`
  have hex : ∃ h ∈ Lrel v, proj hs k (emb h) ≠ 0 := by
    by_contra hno
    push_neg at hno
    have hle := vperp_le v hv (Lsp hs k) fun h hh => by
      have := sub_proj_mem hs k (emb h); rwa [hno h hh, sub_zero] at this
    have := Submodule.finrank_mono hle
    rw [finrank_vperp v hv, finrank_Lsp hs k hP.indep] at this
    omega
  obtain ⟨D, hD, hint⟩ := proj_integral hs k hP.indep
  have hDr : (0 : ℝ) < D := by exact_mod_cast hD
  -- the integer values
  choose z hz using hint
  have hzpos : ∀ h, proj hs k (emb h) ≠ 0 → 0 < z h := by
    intro h hp
    have : (0 : ℝ) < D * ‖proj hs k (emb h)‖ ^ 2 := by positivity
    rw [hz] at this; exact_mod_cast this
  set T : ℕ → Prop := fun N => ∃ h ∈ Lrel v, proj hs k (emb h) ≠ 0 ∧ (z h).toNat = N
  have hT : ∃ N, T N := by obtain ⟨h, hh, hp⟩ := hex; exact ⟨_, h, hh, hp, rfl⟩
  obtain ⟨u, hu, hup, huN⟩ := Nat.find_spec hT
  have hmin : ∀ h ∈ Lrel v, proj hs k (emb h) ≠ 0 →
      ‖proj hs k (emb u)‖ ^ 2 ≤ ‖proj hs k (emb h)‖ ^ 2 := by
    intro h hh hp
    have h1 := Nat.find_min' hT ⟨h, hh, hp, rfl⟩
    rw [← huN] at h1
    have h2 : z u ≤ z h := by
      have := hzpos u hup; have := hzpos h hp; omega
    have h3 : (D : ℝ) * ‖proj hs k (emb u)‖ ^ 2 ≤ D * ‖proj hs k (emb h)‖ ^ 2 := by
      rw [hz, hz]; exact_mod_cast h2
    exact le_of_mul_le_mul_left h3 hDr
  set hs' : ℕ → Fin n → ℤ := fun j => if j = k then u else hs j
  have hs'lt : ∀ j, j < k → hs' j = hs j := fun j hj => by simp [hs', show j ≠ k by omega]
  have hs'k : hs' k = u := by simp [hs']
  set g := proj hs k (emb u)
  refine ⟨hs', ⟨fun i hi => ?_, ?_, fun h hh hL => ?_, fun i hi h hh hp => ?_⟩⟩
  · rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
    · rw [hs'lt i hi]; exact hP.mem i hi
    · rw [hs'k]; exact hu
  · have e : (fun i : Fin (k + 1) => emb (hs' i)) = Fin.snoc (fun i : Fin k => emb (hs i)) (emb u) := by
      funext i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp [hs'k]
      · simp [Fin.snoc_castSucc, hs'lt j j.2]
    rw [e]
    refine hP.indep.finSnoc ?_
    rw [← Lsp_eq]
    exact not_mem_Lsp_of_proj hs k _ hup
  · -- saturation
    rw [show Lsp hs' (k + 1) = Submodule.span ℝ {emb u} ⊔ Lsp hs k by
      rw [Lsp_succ, Lsp_update hs k u k le_rfl, hs'k]] at hL
    obtain ⟨s, hs1, w, hw, hsw⟩ := Submodule.mem_sup.1 hL
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hs1
    have hg0 : g ≠ 0 := hup
    have hg2 : 0 < ‖g‖ ^ 2 := by positivity
    have hlin : ∀ (x y : E n) (c : ℝ), proj hs k (c • x + y) = c • proj hs k x + proj hs k y := by
      intro x y c; simp only [proj, map_add, map_smul]
    have hpr : proj hs k (emb h) = t • g := by
      rw [← hsw, hlin, show proj hs k w = 0 from Submodule.starProjection_orthogonal_apply_eq_zero hw, add_zero]
    set a := Int.floor t
    set h2 := h - a • u
    have hh2 : h2 ∈ Lrel v := Lrel_sub_smul v h u a hh hu
    have hpr2 : proj hs k (emb h2) = (t - a) • g := by
      have : emb h2 = (-(a : ℝ)) • emb u + emb h := by
        simp only [h2, emb_sub, emb_smul]; rw [neg_smul]; abel
      rw [this, hlin, hpr, sub_smul, neg_smul]; abel
    have hta : t = a := by
      by_contra hne
      have hf0 : 0 < t - a := by
        have := Int.floor_le t; rcases this.lt_or_eq with h' | h'
        · linarith
        · exact absurd h'.symm hne
      have hf1 : t - a < 1 := by have := Int.lt_floor_add_one t; simp only [a]; linarith
      have hp2 : proj hs k (emb h2) ≠ 0 := by
        rw [hpr2]; exact smul_ne_zero hf0.ne' hg0
      have := hmin h2 hh2 hp2
      rw [hpr2, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs] at this
      have : 1 * ‖g‖ ^ 2 ≤ (t - a) ^ 2 * ‖g‖ ^ 2 := by simpa [g] using this
      have := le_of_mul_le_mul_right this hg2
      nlinarith
    have hw2 : emb h2 = w := by
      simp only [h2, emb_sub, emb_smul]; rw [← hsw, ← hta]; abel
    obtain ⟨c, hc⟩ := hP.sat h2 hh2 (hw2 ▸ hw)
    refine ⟨Fin.snoc c a, ?_⟩
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last, Fin.coe_castSucc, Fin.val_last, hs'k]
    rw [show (∑ i : Fin k, c i • hs' i) = ∑ i : Fin k, c i • hs i from
      Finset.sum_congr rfl fun i _ => by rw [hs'lt i i.2], ← hc]
    simp [h2]
  · rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
    · rw [show proj hs' i = proj hs i from funext (proj_update hs k u i hi.le)] at hp ⊢
      rw [hs'lt i hi]
      exact hP.short i hi h hh hp
    · rw [show proj hs' i = proj hs i from funext (proj_update hs i u i le_rfl)] at hp ⊢
      rw [hs'k]
      exact hmin h hh hp

theorem preflag_zero (v : Fin n → ℤ) : PreFlag v (fun _ => 0) 0 := by
  refine ⟨fun i hi => absurd hi (Nat.not_lt_zero _), linearIndependent_empty_type, fun h _ hL => ?_,
    fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  rw [Lsp_zero, Submodule.mem_bot] at hL
  refine ⟨Fin.elim0, ?_⟩
  funext j
  have := congrArg (fun x : E n => x j) hL
  simpa [emb] using this

theorem preflag_all (v : Fin n → ℤ) (hv : v ≠ 0) : ∀ k, k ≤ n - 1 → ∃ hs, PreFlag v hs k := by
  intro k
  induction k with
  | zero => intro _; exact ⟨_, preflag_zero v⟩
  | succ k ih =>
    intro hk
    obtain ⟨hs, hP⟩ := ih (by omega)
    exact preflag_step v hv hs k (by omega) hP

/-- **Flags exist.** -/
theorem flag_exists (v : Fin n → ℤ) (hv : v ≠ 0) : ∃ hs, IsFlag v hs := by
  obtain ⟨hs, hP⟩ := preflag_all v hv (n - 1) le_rfl
  have hfull : Lsp hs (n - 1) = (ℝ ∙ emb v)ᗮ :=
    Submodule.eq_of_le_of_finrank_eq (Lsp_le_vperp v hs _ hP.mem)
      (by rw [finrank_Lsp hs _ hP.indep, finrank_vperp v hv])
  refine ⟨hs, hP.mem, hP.indep, fun h hh => ?_, fun k hk h hh hp => hP.short k hk h hh hp⟩
  exact hP.sat h hh (hfull ▸ mem_vperp v h hh)

end Gen5.Flag
