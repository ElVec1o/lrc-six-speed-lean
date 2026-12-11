import LRSpectrumFull.Sext6.Gen5.LeafBall

/-!
# Gen5 lane B: the polygon lemma at a leaf (FABLE_STAGE3 Section 5)   (2026-12-10)

`leaf_poly`: for a leaf with an alive polygon (`polyOK`), if `v ≠ 0` with a flag through the leaf is not lonely,
the leaf line `(s x, s y)` is not killed by the polygon (`polyKill = false`). Proof: otherwise a multiple `q z` lies
between the values of the line at two vertices; the segment between them has a point `Q` with `c·Q = q z`, alive by
convexity; `x = (Q₁ b'₁ + Q₂ b'₂)/q` is integral on the whole flag, so Lemma 14.2 with radius 0 makes `v` lonely.
-/

namespace Gen5

open Matrix RealInnerProductSpace

theorem foldl_min_mem : ∀ (xs : List Int) (x : Int), xs.foldl min x ∈ x :: xs
  | [], x => by simp
  | y :: ys, x => by
    rcases List.mem_cons.1 (foldl_min_mem ys (min x y)) with h | h
    · simp only [List.foldl_cons, h]
      rcases min_choice x y with e | e <;> simp [e]
    · simp only [List.foldl_cons]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)

theorem foldl_max_mem : ∀ (xs : List Int) (x : Int), xs.foldl max x ∈ x :: xs
  | [], x => by simp
  | y :: ys, x => by
    rcases List.mem_cons.1 (foldl_max_mem ys (max x y)) with h | h
    · simp only [List.foldl_cons, h]
      rcases max_choice x y with e | e <;> simp [e]
    · simp only [List.foldl_cons]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)

theorem dZ_strip (a : ℝ) (k : ℤ) (h1 : (k : ℝ) + 1 / 5 ≤ a) (h2 : a ≤ k + 4 / 5) : 1 / 5 ≤ Flag.dZ a := by
  have hf : Int.floor a = k := by
    rw [Int.floor_eq_iff]; constructor <;> linarith
  have : Int.fract a = a - k := by rw [Int.fract, hf]
  rw [Flag.dZ, this]
  exact le_min (by linarith) (by linarith)

theorem leaf_poly (R : Rep) (hR : repDataOK R = true) (v : Fin 5 → ℤ) (hv : v ≠ 0) (hs : ℕ → Fin 5 → ℤ)
    (hF : Flag.IsFlag v hs) (h0 : hs 0 = V5 R.h1) (h1 : hs 1 = V5 R.h2) (L : Leaf)
    (hM : mOK R L.M [(M3 R.b *ᵥ hs 2) 0, (M3 R.b *ᵥ hs 2) 1, (M3 R.b *ᵥ hs 2) 2]
      (quad R.adj [(M3 R.b *ᵥ hs 2) 0, (M3 R.b *ᵥ hs 2) 1, (M3 R.b *ᵥ hs 2) 2]) = true)
    (hpo : polyOK (leafData R L).bp L = true)
    (hNL : ¬ ∃ t : ℝ, ∀ j, (1 : ℝ) / 5 ≤ Flag.dZ ((v j : ℝ) * t))
    (s : Int) (hs1 : s = 1 ∨ s = -1) :
    polyKill L.q L.poly (s * (M2 (leafData R L).bp *ᵥ hs 3) 0) (s * (M2 (leafData R L).bp *ᵥ hs 3) 1) = false := by
  obtain ⟨hspan, -, -, -⟩ := leaf_setup R hR v hs hF h0 h1 L hM
  set U := M2 (leafData R L).bp
  set c1 := s * (U *ᵥ hs 3) 0
  set c2 := s * (U *ᵥ hs 3) 1
  simp only [polyOK, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true, List.mem_range,
    forceI_eq] at hpo
  obtain ⟨⟨⟨hq, -⟩, -⟩, hv5⟩ := hpo
  have hU : ∀ (j : Nat) (hj : j < 5), ((leafData R L).bp.getD 0 []).getD j 0 = U 0 ⟨j, hj⟩ ∧
      ((leafData R L).bp.getD 1 []).getD j 0 = U 1 ⟨j, hj⟩ := fun j hj => ⟨rfl, rfl⟩
  by_contra hk
  rw [Bool.not_eq_false] at hk
  unfold polyKill at hk
  generalize hws : L.poly.map (fun p => c1 * p.1 + c2 * p.2) = ws at hk
  rcases ws with _ | ⟨w0, wr⟩
  · simp at hk
  simp only [decide_eq_true_eq] at hk
  set lo := wr.foldl min w0
  set hi := wr.foldl max w0
  set z := -((-lo) / L.q)
  have hlo : lo ≤ L.q * z := by
    have := Int.ediv_mul_le (-lo) hq.ne'
    simp only [z]; linarith [mul_comm L.q ((-lo) / L.q)]
  -- vertices attaining `lo` and `hi`
  have hmem : ∀ w ∈ w0 :: wr, ∃ p ∈ L.poly, c1 * p.1 + c2 * p.2 = w := by
    intro w hw; rw [← hws] at hw; simpa using hw
  obtain ⟨P, hP, hPv⟩ := hmem lo (foldl_min_mem wr w0)
  obtain ⟨P', hP', hP'v⟩ := hmem hi (foldl_max_mem wr w0)
  obtain ⟨t, ht0, ht1, hQ⟩ := polygon_segment (c1 : ℝ) c2 ((P.1 : ℝ), (P.2 : ℝ)) ((P'.1 : ℝ), (P'.2 : ℝ))
    ((L.q : ℝ) * z) (by simp only; exact_mod_cast hPv.le.trans hlo) (by simp only; exact_mod_cast hk.trans hP'v.symm.le)
  set Q1 : ℝ := P.1 + t * (P'.1 - P.1)
  set Q2 : ℝ := P.2 + t * (P'.2 - P.2)
  have hqr : (0 : ℝ) < L.q := by exact_mod_cast hq
  -- the point
  set B : Matrix (Fin 2) (Fin 5) ℝ := U.map (Int.cast : ℤ → ℝ)
  set x : Flag.E 5 := (1 / (L.q : ℝ)) • Flag.tl (Bᵀ *ᵥ ![Q1, Q2])
  have hxo : x ∈ (Flag.Lsp hs 3)ᗮ := by
    refine Submodule.smul_mem _ _ ?_
    rw [Flag.tl_mulVec_transpose, ← hspan]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hxj : ∀ j : Fin 5, x j = ((U 0 j : ℝ) * Q1 + (U 1 j : ℝ) * Q2) / L.q := by
    intro j
    simp [x, Flag.tl, B, mulVec, dotProduct, Fin.sum_univ_two, transpose_apply]
    ring
  have hss : (s : ℝ) * s = 1 := by rcases hs1 with rfl | rfl <;> norm_num
  apply hNL
  refine Flag.alive_lonely v hv hs hF 4 (by norm_num) x (fun i hi => ?_) (1 / 5) 0 le_rfl (fun j => ?_) ?_
  · rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
    · exact ⟨0, by
        rw [Int.cast_zero]
        exact Submodule.inner_right_of_mem_orthogonal (Flag.mem_Lsp_of_lt hs hi) hxo⟩
    · refine ⟨s * z, ?_⟩
      have e : ⟪Flag.emb (hs 3), x⟫ = (((U *ᵥ hs 3) 0 : ℤ) * Q1 + ((U *ᵥ hs 3) 1 : ℤ) * Q2) / L.q := by
        rw [Flag.inner_emb_apply]
        simp only [hxj]
        simp [mulVec, dotProduct, Fin.sum_univ_five]
        ring
      rw [e]
      have hQ' : (c1 : ℝ) * Q1 + c2 * Q2 = L.q * z := hQ
      simp only [c1, c2] at hQ'
      push_cast at hQ' ⊢
      field_simp
      linear_combination (s : ℝ) * hQ' - ((((U *ᵥ hs 3) 0 : ℤ) : ℝ) * Q1 + (((U *ᵥ hs 3) 1 : ℤ) : ℝ) * Q2) * hss
  · rw [zero_mul]
    have hPj := (hv5 P hP j j.2)
    have hP'j := (hv5 P' hP' j j.2)
    obtain ⟨a, b⟩ := constraint_segment (U 0 j : ℝ) (U 1 j) ((L.q : ℝ) * (5 * L.kap.getD j 0 + 1) / 5)
      ((L.q : ℝ) * (5 * L.kap.getD j 0 + 4) / 5) ((P.1 : ℝ), (P.2 : ℝ)) ((P'.1 : ℝ), (P'.2 : ℝ)) t ht0 ht1
      (by
        have h1' : ((L.q * (5 * L.kap.getD j 0 + 1) : ℤ) : ℝ) ≤ ((5 * (U 0 j * P.1 + U 1 j * P.2) : ℤ) : ℝ) := by
          exact_mod_cast hPj.1
        have h2' : ((5 * (U 0 j * P.1 + U 1 j * P.2) : ℤ) : ℝ) ≤ ((L.q * (5 * L.kap.getD j 0 + 4) : ℤ) : ℝ) := by
          exact_mod_cast hPj.2
        push_cast at h1' h2'
        constructor <;> simp only <;> linarith)
      (by
        have h1' : ((L.q * (5 * L.kap.getD j 0 + 1) : ℤ) : ℝ) ≤ ((5 * (U 0 j * P'.1 + U 1 j * P'.2) : ℤ) : ℝ) := by
          exact_mod_cast hP'j.1
        have h2' : ((5 * (U 0 j * P'.1 + U 1 j * P'.2) : ℤ) : ℝ) ≤ ((L.q * (5 * L.kap.getD j 0 + 4) : ℤ) : ℝ) := by
          exact_mod_cast hP'j.2
        push_cast at h1' h2'
        constructor <;> simp only <;> linarith)
    have hd := dZ_strip (x j) (L.kap.getD j 0) (by
        rw [hxj, le_div_iff₀ hqr]; simp only [Q1, Q2] at a ⊢; nlinarith)
      (by rw [hxj, div_le_iff₀ hqr]; simp only [Q1, Q2] at b ⊢; nlinarith)
    linarith
  · simp

end Gen5

#print axioms Gen5.leaf_poly
