import LRSpectrumFull.Sext6.Gen5.Dead
import LRSpectrumFull.Sext6.Gen5.FlagEx

/-!
# Gen5 lane B: non-admissible children and the line of a leaf   (2026-12-10)

* `vec_in_rows` (generic `n`) — rows with invertible Gram matrix orthogonal to `h₁ … h_{k+1}`, `d + k + 1 = n`:
  `v` is a real combination of the rows.
* `vec_on_line` (generic `n`, `d = 2`) — moreover, with `c_i = ⟪B_i, h_{k+2}⟫` (`k + 2 < n`):
  `v = λ (−c₂ B₀ + c₁ B₁)` for a real `λ`.
* `child_rows` (`n = 5`) — the rows `bp = M b` of a child of a certified rep passing `mOK` satisfy the hypotheses.
* `nadm_rep` — a child passing `nadmOK` carries no admissible `v`.
-/

namespace Gen5.Flag

open RealInnerProductSpace Matrix

variable {n : ℕ}

theorem emb_mem_orth (v : Fin n → ℤ) (hs : ℕ → Fin n → ℤ) (hF : IsFlag v hs) (k : ℕ) (hk : k ≤ n - 1) :
    emb v ∈ (Lsp hs k)ᗮ := by
  rw [Submodule.mem_orthogonal]
  intro u hu
  have := Lsp_le_vperp v hs k (fun i hi => hF.mem i (by omega)) hu
  rw [Submodule.mem_orthogonal_singleton_iff_inner_right] at this
  rw [real_inner_comm]; exact this

theorem vec_in_rows (v : Fin n → ℤ) (hs : ℕ → Fin n → ℤ) (hF : IsFlag v hs) (k : ℕ) (hk : k + 1 ≤ n - 1)
    {d : ℕ} (hd : d + (k + 1) = n) (B : Matrix (Fin d) (Fin n) ℝ) (hG : IsUnit (B * Bᵀ).det)
    (horth : ∀ i, ∀ j, j < k + 1 → ⟪tl (B i), emb (hs j)⟫ = 0) :
    ∃ a : Fin d → ℝ, ∀ j, (v j : ℝ) = ∑ i, a i * B i j := by
  have hsp := rows_span v hs hF k hk hd B hG horth
  have hv := emb_mem_orth v hs hF (k + 1) hk
  rw [← hsp, Submodule.mem_span_range_iff_exists_fun] at hv
  obtain ⟨a, ha⟩ := hv
  refine ⟨a, fun j => ?_⟩
  have := congrArg (fun x : E n => x j) ha
  simp [emb, tl, Finset.sum_apply] at this
  rw [← this]

theorem vec_on_line (v : Fin n → ℤ) (hs : ℕ → Fin n → ℤ) (hF : IsFlag v hs) (k : ℕ) (hk : k + 2 < n)
    (hd : 2 + (k + 1) = n) (B : Matrix (Fin 2) (Fin n) ℝ) (hG : IsUnit (B * Bᵀ).det)
    (horth : ∀ i, ∀ j, j < k + 1 → ⟪tl (B i), emb (hs j)⟫ = 0) :
    (⟪tl (B 0), emb (hs (k + 1))⟫ ≠ 0 ∨ ⟪tl (B 1), emb (hs (k + 1))⟫ ≠ 0) ∧
    ∃ lam : ℝ, ∀ j, (v j : ℝ) =
      lam * (-⟪tl (B 1), emb (hs (k + 1))⟫ * B 0 j + ⟪tl (B 0), emb (hs (k + 1))⟫ * B 1 j) := by
  obtain ⟨a, ha⟩ := vec_in_rows v hs hF k (by omega) hd B hG horth
  set c1 := ⟪tl (B 0), emb (hs (k + 1))⟫
  set c2 := ⟪tl (B 1), emb (hs (k + 1))⟫
  -- `v ⊥ h_{k+2}`
  have hvh : a 0 * c1 + a 1 * c2 = 0 := by
    have h0 : ∑ j, (hs (k + 1) j : ℝ) * v j = 0 := by
      have := hF.mem (k + 1) (by omega)
      simp only [Lrel, Set.mem_setOf_eq] at this
      exact_mod_cast this
    simp only [ha, Fin.sum_univ_two] at h0
    simp only [c1, c2, emb_eq, inner_tl, dotProduct]
    rw [← h0, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hne : c1 ≠ 0 ∨ c2 ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    have hsp := rows_span v hs hF k (by omega) hd B hG horth
    have hmem : emb (hs (k + 1)) ∈ Lsp hs (k + 1) := by
      rw [← Submodule.orthogonal_orthogonal (Lsp hs (k + 1)), ← hsp, Submodule.mem_orthogonal']
      intro u hu
      refine Submodule.span_induction (p := fun u _ => ⟪emb (hs (k + 1)), u⟫ = 0) ?_ ?_ ?_ ?_ hu
      · rintro _ ⟨i, rfl⟩
        rw [real_inner_comm]
        fin_cases i
        · exact hcon.1
        · exact hcon.2
      · simp
      · intro x y _ _ hx hy; rw [inner_add_right, hx, hy, add_zero]
      · intro r x _ hx; rw [inner_smul_right, hx, mul_zero]
    apply proj_ne_zero v hs hF (k + 1) (by omega)
    have h1 := proj_mem hs (k + 1) (emb (hs (k + 1)))
    have h2 : proj hs (k + 1) (emb (hs (k + 1))) ∈ Lsp hs (k + 1) := by
      have := Submodule.sub_mem _ hmem (sub_proj_mem hs (k + 1) (emb (hs (k + 1))))
      simpa using this
    exact inner_self_eq_zero.1 (Submodule.inner_right_of_mem_orthogonal h2 h1)
  refine ⟨hne, ?_⟩
  rcases hne with h1 | h2
  · refine ⟨a 1 / c1, fun j => ?_⟩
    rw [ha, Fin.sum_univ_two]
    have : a 0 = -(a 1 * c2) / c1 := by field_simp; linarith
    rw [this]; field_simp; try ring
  · refine ⟨-(a 0 / c2), fun j => ?_⟩
    rw [ha, Fin.sum_univ_two]
    have : a 1 = -(a 0 * c1) / c2 := by field_simp; linarith
    rw [this]; field_simp; try ring

end Gen5.Flag

namespace Gen5

open Matrix RealInnerProductSpace

/-- rows of a list matrix with two rows -/
def M2 (bp : List (List Int)) : Matrix (Fin 2) (Fin 5) ℤ := fun i j => (bp.getD i []).getD j 0

theorem mOK_shape (R : Rep) (M : List (List Int)) (c : List Int) (N : Int) (h : mOK R M c N = true) :
    ∃ m00 m01 m02 m10 m11 m12 : Int, M = [[m00, m01, m02], [m10, m11, m12]] := by
  simp only [mOK, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  obtain ⟨⟨hl, hr⟩, -⟩ := h
  obtain ⟨u, w, rfl⟩ := List.length_eq_two.1 hl
  obtain ⟨⟨lu, -⟩, ⟨lw, -⟩⟩ : (u.length = 3 ∧ _) ∧ (w.length = 3 ∧ _) := by
    exact ⟨hr u (by simp), hr w (by simp)⟩
  obtain ⟨a, b, c', rfl⟩ := List.length_eq_three.1 lu
  obtain ⟨d, e, f, rfl⟩ := List.length_eq_three.1 lw
  exact ⟨_, _, _, _, _, _, rfl⟩

/-- the child rows `bp = M b` in matrix form -/
theorem M2_eq (R : Rep) (hR : repDataOK R = true) (m00 m01 m02 m10 m11 m12 : Int) (i : Fin 2) (j : Fin 5) :
    M2 ([[m00, m01, m02], [m10, m11, m12]].map fun r => vecMat r R.b) i j =
      ((!![m00, m01, m02; m10, m11, m12] : Matrix (Fin 2) (Fin 3) ℤ) * M3 R.b) i j := by
  obtain ⟨r0, r1, r2, hb, l0, l1, l2, -⟩ := rep_gram R hR
  have hj : (j : Nat) < r0.length := by rw [l0]; exact j.2
  fin_cases i <;>
    simp [M2, vecMat, hb, l0, col, dot, M3, mul_apply, Fin.sum_univ_three, hj] <;> ring

theorem gram_M3 (R : Rep) (hR : repDataOK R = true) (k k' : Fin 3) :
    (M3 R.b * (M3 R.b)ᵀ) k k' = R.g.getD (3 * k + k') 0 := by
  have hg : R.g = flat (gram R.b) := by
    simp only [repDataOK, Bool.and_eq_true, beq_iff_eq] at hR; tauto
  obtain ⟨r0, r1, r2, hb, l0, l1, l2, -⟩ := rep_gram R hR
  have e : ∀ (x y : List Int), x.length = 5 → y.length = 5 →
      dot x y = ∑ j : Fin 5, x.getD j 0 * y.getD j 0 := by
    intro x y _ hy; rw [dot_V5 _ _ hy]; rfl
  rw [hg, hb, mul_apply]
  fin_cases k <;> fin_cases k' <;> simp [gram, flat, e _ _ l0 l0, e _ _ l0 l1, e _ _ l0 l2, e _ _ l1 l0,
    e _ _ l1 l1, e _ _ l1 l2, e _ _ l2 l0, e _ _ l2 l1, e _ _ l2 l2, M3, hb]

/-- **The child rows.** For a child `M` of a certified rep (`mOK` with `N = quad adj c`, `c` the class of `h₃`),
the rows `bp = M b` have Gram determinant `N > 0` and are orthogonal to `h₁, h₂, h₃`. -/
theorem child_rows (R : Rep) (hR : repDataOK R = true) (v : Fin 5 → ℤ) (hs : ℕ → Fin 5 → ℤ)
    (hF : Flag.IsFlag v hs) (h0 : hs 0 = V5 R.h1) (h1 : hs 1 = V5 R.h2) (M : List (List Int))
    (hM : mOK R M [(M3 R.b *ᵥ hs 2) 0, (M3 R.b *ᵥ hs 2) 1, (M3 R.b *ᵥ hs 2) 2]
      (quad R.adj [(M3 R.b *ᵥ hs 2) 0, (M3 R.b *ᵥ hs 2) 1, (M3 R.b *ᵥ hs 2) 2]) = true) :
    (M2 (M.map fun r => vecMat r R.b) * (M2 (M.map fun r => vecMat r R.b))ᵀ).det =
      adjN R ((M3 R.b *ᵥ hs 2) 0) ((M3 R.b *ᵥ hs 2) 1) ((M3 R.b *ᵥ hs 2) 2) ∧
    IsUnit (((M2 (M.map fun r => vecMat r R.b)).map (Int.cast : ℤ → ℝ)) *
      ((M2 (M.map fun r => vecMat r R.b)).map (Int.cast : ℤ → ℝ))ᵀ).det ∧
    ∀ i, ∀ j, j < 2 + 1 →
      ⟪Flag.tl (((M2 (M.map fun r => vecMat r R.b)).map (Int.cast : ℤ → ℝ)) i), Flag.emb (hs j)⟫ = 0 := by
  obtain ⟨m00, m01, m02, m10, m11, m12, rfl⟩ := mOK_shape R _ _ _ hM
  set Mz : Matrix (Fin 2) (Fin 3) ℤ := !![m00, m01, m02; m10, m11, m12]
  set Bz := M3 R.b
  set U := M2 ([[m00, m01, m02], [m10, m11, m12]].map fun r => vecMat r R.b)
  have hU : U = Mz * Bz := by ext i j; exact M2_eq R hR _ _ _ _ _ _ i j
  set c := Bz *ᵥ hs 2
  have hm2 := mm2_rep R hR v hs hF h0 h1
  have hmpos := Flag.mm_pos v hs hF 2 (by norm_num)
  have hRD : 0 < R.D := by
    simp only [repDataOK, Bool.and_eq_true, decide_eq_true_eq] at hR; tauto
  have hNpos : 0 < adjN R (c 0) (c 1) (c 2) := by
    rw [hm2] at hmpos
    have := (div_pos_iff_of_pos_right (by exact_mod_cast hRD : (0 : ℝ) < R.D)).1 hmpos
    exact_mod_cast this
  have hR0 := hR
  rw [quad_adjN R hR] at hM
  simp only [mOK, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hM
  obtain ⟨⟨-, hrow⟩, hdet⟩ := hM
  have hr0 := (hrow [m00, m01, m02] (by simp)).2
  have hr1 := (hrow [m10, m11, m12] (by simp)).2
  simp only [beq_iff_eq] at hr0 hr1
  have hGz : U * Uᵀ = Mz * (Bz * Bzᵀ) * Mzᵀ := by
    rw [hU, transpose_mul, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc]
  have hg : R.g = flat (gram R.b) := by
    have h := hR0; simp only [repDataOK, Bool.and_eq_true, beq_iff_eq] at h; tauto
  obtain ⟨r0, r1, r2, hb, -⟩ := rep_gram R hR0
  have hGe := gram_M3 R hR0
  obtain ⟨G, hGdef⟩ : ∃ G, G = Bz * Bzᵀ := ⟨_, rfl⟩
  rw [← hGdef] at hGe hGz
  have hdz : (U * Uᵀ).det = adjN R (c 0) (c 1) (c 2) := by
    rw [hGz, ← hdet, det_fin_two]
    simp only [mul_apply, Fin.sum_univ_three, transpose_apply, hGe]
    simp [Mz, mOK.gram', rows3, matVec, dot, flat, hg, hb, gram]
    ring
  refine ⟨hdz, ?_, ?_⟩
  · -- Gram determinant
    have hmap : (U.map (Int.cast : ℤ → ℝ)) * (U.map (Int.cast : ℤ → ℝ))ᵀ = (U * Uᵀ).map (Int.cast : ℤ → ℝ) := by
      ext i j; simp [mul_apply, transpose_apply]
    rw [hmap, show ((U * Uᵀ).map (Int.cast : ℤ → ℝ)) = (Int.castRingHom ℝ).mapMatrix (U * Uᵀ) from rfl,
      ← RingHom.map_det, hdz]
    exact isUnit_iff_ne_zero.2 (by simp; exact hNpos.ne')
  · intro i j hj
    have hsum : ∀ y : Fin 5 → ℤ, ⟪Flag.tl ((U.map (Int.cast : ℤ → ℝ)) i), Flag.emb y⟫ =
        (((Mz *ᵥ (Bz *ᵥ y)) i : ℤ) : ℝ) := by
      intro y
      rw [Flag.emb_eq, Flag.inner_tl, hU]
      simp [mulVec, dotProduct, mul_apply, Fin.sum_univ_three, Fin.sum_univ_five]
      ring
    rw [hsum]
    have hz : ∀ l : Fin 3, (Bz *ᵥ hs 0) l = 0 ∧ (Bz *ᵥ hs 1) l = 0 := by
      simp only [repDataOK, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hR
      have hort : ∀ x ∈ R.b, dot x R.h1 = 0 ∧ dot x R.h2 = 0 := by
        intro x hx; have := hR.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 x hx; simpa using this
      have lh1 : R.h1.length = 5 := by tauto
      have lh2 : R.h2.length = 5 := by tauto
      obtain ⟨r0, r1, r2, hb, -⟩ := rep_gram R hR0
      intro l
      have hl : R.b.getD l [] ∈ R.b := by fin_cases l <;> simp [hb]
      constructor
      · rw [h0]; have := (hort _ hl).1; rw [dot_V5 _ _ lh1] at this; exact this
      · rw [h1]; have := (hort _ hl).2; rw [dot_V5 _ _ lh2] at this; exact this
    have hj3 : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    rcases hj3 with rfl | rfl | rfl
    · have : Bz *ᵥ hs 0 = 0 := funext fun l => (hz l).1
      simp [this]
    · have : Bz *ᵥ hs 1 = 0 := funext fun l => (hz l).2
      simp [this]
    · fin_cases i
      · simp [Mz, mulVec, dotProduct, Fin.sum_univ_three]
        simp [dot] at hr0; simp only [c, mulVec, dotProduct] at hr0
        have h' : m00 * ∑ x, Bz 0 x * hs 2 x + m01 * ∑ x, Bz 1 x * hs 2 x + m02 * ∑ x, Bz 2 x * hs 2 x = 0 := by
          linarith
        exact_mod_cast h'
      · simp [Mz, mulVec, dotProduct, Fin.sum_univ_three]
        simp [dot] at hr1; simp only [c, mulVec, dotProduct] at hr1
        have h' : m10 * ∑ x, Bz 0 x * hs 2 x + m11 * ∑ x, Bz 1 x * hs 2 x + m12 * ∑ x, Bz 2 x * hs 2 x = 0 := by
          linarith
        exact_mod_cast h'

/-- **Non-admissible children.** -/
theorem nadm_rep (R : Rep) (hR : repDataOK R = true) (v : Fin 5 → ℤ) (hs : ℕ → Fin 5 → ℤ)
    (hF : Flag.IsFlag v hs) (h0 : hs 0 = V5 R.h1) (h1 : hs 1 = V5 R.h2) (M : List (List Int))
    (hM : mOK R M [(M3 R.b *ᵥ hs 2) 0, (M3 R.b *ᵥ hs 2) 1, (M3 R.b *ᵥ hs 2) 2]
      (quad R.adj [(M3 R.b *ᵥ hs 2) 0, (M3 R.b *ᵥ hs 2) 1, (M3 R.b *ᵥ hs 2) 2]) = true)
    (hna : nadmOK (M.map fun r => vecMat r R.b) = true) :
    ¬ ((∀ i, v i ≠ 0) ∧ ∀ i j, i ≠ j → (v i).natAbs ≠ (v j).natAbs) := by
  obtain ⟨-, hG, horth⟩ := child_rows R hR v hs hF h0 h1 M hM
  obtain ⟨a, ha⟩ := Flag.vec_in_rows v hs hF 2 (by norm_num) (by norm_num) _ hG horth
  obtain ⟨m00, m01, m02, m10, m11, m12, rfl⟩ := mOK_shape R _ _ _ hM
  set U := M2 ([[m00, m01, m02], [m10, m11, m12]].map fun r => vecMat r R.b)
  have hcol : ∀ j : Nat, (hj : j < 5) →
      col ([[m00, m01, m02], [m10, m11, m12]].map fun r => vecMat r R.b) j = [U 0 ⟨j, hj⟩, U 1 ⟨j, hj⟩] := by
    intro j hj; simp [col, U, M2]
  rintro ⟨hz, hd⟩
  simp only [nadmOK, Bool.or_eq_true, List.any_eq_true, List.mem_range, List.all_eq_true, beq_iff_eq,
    Bool.and_eq_true, decide_eq_true_eq] at hna
  rcases hna with ⟨j, hj, hc⟩ | ⟨j, hj, l, hl, hjl, he⟩
  · rw [hcol j hj] at hc
    apply hz ⟨j, hj⟩
    have e0 := hc (U 0 ⟨j, hj⟩) (by simp)
    have e1 := hc (U 1 ⟨j, hj⟩) (by simp)
    have := ha ⟨j, hj⟩
    simp only [Fin.sum_univ_two, map_apply, e0, e1, Int.cast_zero, mul_zero, add_zero] at this
    exact_mod_cast this
  · rw [hcol j hj, hcol l hl] at he
    apply hd ⟨j, hj⟩ ⟨l, hl⟩ (by intro e; simp at e; omega)
    have vj := ha ⟨j, hj⟩
    have vl := ha ⟨l, hl⟩
    simp only [Fin.sum_univ_two, map_apply] at vj vl
    rcases he with e | e
    · simp only [List.cons.injEq, and_true] at e
      rw [e.1, e.2] at vj
      have : v ⟨j, hj⟩ = v ⟨l, hl⟩ := by exact_mod_cast vj.trans vl.symm
      rw [this]
    · simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at e
      rw [e.1, e.2] at vj
      have : v ⟨j, hj⟩ = -v ⟨l, hl⟩ := by
        have : (v ⟨j, hj⟩ : ℝ) = -(v ⟨l, hl⟩ : ℝ) := by rw [vj, vl]; push_cast; ring
        exact_mod_cast this
      rw [this, Int.natAbs_neg]

end Gen5

#print axioms Gen5.Flag.vec_on_line
#print axioms Gen5.child_rows
#print axioms Gen5.nadm_rep
