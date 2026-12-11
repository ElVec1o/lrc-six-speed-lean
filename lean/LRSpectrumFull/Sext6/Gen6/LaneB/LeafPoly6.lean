import LRSpectrumFull.Sext6.Gen6.LaneB.LeafGcd6
import LRSpectrumFull.Sext6.Gen5.LeafPoly

/-!
# Lane B, n = 6, step 2: the polygon lemma at a node leaf   (2026-12-10)
Port of Gen5 `leaf_poly` (threshold 1/6, integrality step at `hs 4`, `alive_lonely` with radius 0 at depth 5).
-/

namespace Gen6

open Matrix RealInnerProductSpace Gen5

theorem dZ_strip6 (a : ℝ) (k : ℤ) (h1 : (k : ℝ) + 1 / 6 ≤ a) (h2 : a ≤ k + 5 / 6) : 1 / 6 ≤ Gen5.Flag.dZ a := by
  have hf : Int.floor a = k := by
    rw [Int.floor_eq_iff]; constructor <;> linarith
  have : Int.fract a = a - k := by rw [Int.fract, hf]
  rw [Gen5.Flag.dZ, this]
  exact le_min (by linarith) (by linarith)

theorem leaf_poly6 (R : Rep6) (hR : repDataOK R = true) (v : Fin 6 → ℤ) (hv : v ≠ 0) (hs : ℕ → Fin 6 → ℤ)
    (hF : Gen5.Flag.IsFlag v hs) (h0 : hs 0 = LV R.h1 6) (h1 : hs 1 = LV R.h2 6)
    (N4 : Int) (P : Node3)
    (hP : node3DataOK R [(LM R.b 4 6 *ᵥ hs 2) 0, (LM R.b 4 6 *ᵥ hs 2) 1, (LM R.b 4 6 *ᵥ hs 2) 2,
      (LM R.b 4 6 *ᵥ hs 2) 3] N4 P = true) (L : Leaf)
    (hM : mOK (rows3 P.g) L.M [(LM P.b 3 6 *ᵥ hs 3) 0, (LM P.b 3 6 *ᵥ hs 3) 1, (LM P.b 3 6 *ᵥ hs 3) 2]
      (quad P.adj [(LM P.b 3 6 *ᵥ hs 3) 0, (LM P.b 3 6 *ᵥ hs 3) 1, (LM P.b 3 6 *ᵥ hs 3) 2]) = true)
    (hpo : polyOK (leafData P.b P.D L).bp L = true)
    (hNL : ¬ ∃ t : ℝ, ∀ j, (1 : ℝ) / 6 ≤ Gen5.Flag.dZ ((v j : ℝ) * t))
    (s : Int) (hs1 : s = 1 ∨ s = -1) :
    polyKill L.q L.poly (s * (LM (leafData P.b P.D L).bp 2 6 *ᵥ hs 4) 0) (s * (LM (leafData P.b P.D L).bp 2 6 *ᵥ hs 4) 1) = false := by
  obtain ⟨hspan, -, -, -, -, -, -⟩ := leaf_setup6 R hR v hs hF h0 h1 N4 P hP L hM
  set U := LM (leafData P.b P.D L).bp 2 6
  set c1 := s * (U *ᵥ hs 4) 0
  set c2 := s * (U *ᵥ hs 4) 1
  simp only [polyOK, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true, List.mem_range,
    forceI_eq] at hpo
  obtain ⟨⟨⟨hq, -⟩, -⟩, hv5⟩ := hpo
  have hU : ∀ (j : Nat) (hj : j < 6), ((leafData P.b P.D L).bp.getD 0 []).getD j 0 = U 0 ⟨j, hj⟩ ∧
      ((leafData P.b P.D L).bp.getD 1 []).getD j 0 = U 1 ⟨j, hj⟩ := fun j hj => ⟨rfl, rfl⟩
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
  obtain ⟨Pt, hPm, hPv⟩ := hmem lo (Gen5.foldl_min_mem wr w0)
  obtain ⟨Pt', hP', hP'v⟩ := hmem hi (Gen5.foldl_max_mem wr w0)
  obtain ⟨t, ht0, ht1, hQ⟩ := polygon_segment (c1 : ℝ) c2 ((Pt.1 : ℝ), (Pt.2 : ℝ)) ((Pt'.1 : ℝ), (Pt'.2 : ℝ))
    ((L.q : ℝ) * z) (by simp only; exact_mod_cast hPv.le.trans hlo) (by simp only; exact_mod_cast hk.trans hP'v.symm.le)
  set Q1 : ℝ := Pt.1 + t * (Pt'.1 - Pt.1)
  set Q2 : ℝ := Pt.2 + t * (Pt'.2 - Pt.2)
  have hqr : (0 : ℝ) < L.q := by exact_mod_cast hq
  -- the point
  set B : Matrix (Fin 2) (Fin 6) ℝ := U.map (Int.cast : ℤ → ℝ)
  set x : Gen5.Flag.E 6 := (1 / (L.q : ℝ)) • Gen5.Flag.tl (Bᵀ *ᵥ ![Q1, Q2])
  have hxo : x ∈ (Gen5.Flag.Lsp hs 4)ᗮ := by
    refine Submodule.smul_mem _ _ ?_
    rw [Gen5.Flag.tl_mulVec_transpose, ← hspan]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hxj : ∀ j : Fin 6, x j = ((U 0 j : ℝ) * Q1 + (U 1 j : ℝ) * Q2) / L.q := by
    intro j
    simp [x, Gen5.Flag.tl, B, mulVec, dotProduct, Fin.sum_univ_two, transpose_apply]
    ring
  have hss : (s : ℝ) * s = 1 := by rcases hs1 with rfl | rfl <;> norm_num
  apply hNL
  refine Gen5.Flag.alive_lonely v hv hs hF 5 (by norm_num) x (fun i hi => ?_) (1 / 6) 0 le_rfl (fun j => ?_) ?_
  · rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
    · exact ⟨0, by
        rw [Int.cast_zero]
        exact Submodule.inner_right_of_mem_orthogonal (Gen5.Flag.mem_Lsp_of_lt hs hi) hxo⟩
    · refine ⟨s * z, ?_⟩
      have e : ⟪Gen5.Flag.emb (hs 4), x⟫ = (((U *ᵥ hs 4) 0 : ℤ) * Q1 + ((U *ᵥ hs 4) 1 : ℤ) * Q2) / L.q := by
        rw [Gen5.Flag.inner_emb_apply]
        simp only [hxj]
        simp [mulVec, dotProduct, Fin.sum_univ_six]
        ring
      rw [e]
      have hQ' : (c1 : ℝ) * Q1 + c2 * Q2 = L.q * z := hQ
      simp only [c1, c2] at hQ'
      push_cast at hQ' ⊢
      field_simp
      linear_combination (s : ℝ) * hQ' - ((((U *ᵥ hs 4) 0 : ℤ) : ℝ) * Q1 + (((U *ᵥ hs 4) 1 : ℤ) : ℝ) * Q2) * hss
  · rw [zero_mul]
    have hPj := (hv5 Pt hPm j j.2)
    have hP'j := (hv5 Pt' hP' j j.2)
    obtain ⟨a, b⟩ := constraint_segment (U 0 j : ℝ) (U 1 j) ((L.q : ℝ) * (6 * L.kap.getD j 0 + 1) / 6)
      ((L.q : ℝ) * (6 * L.kap.getD j 0 + 5) / 6) ((Pt.1 : ℝ), (Pt.2 : ℝ)) ((Pt'.1 : ℝ), (Pt'.2 : ℝ)) t ht0 ht1
      (by
        have h1' : ((L.q * (6 * L.kap.getD j 0 + 1) : ℤ) : ℝ) ≤ ((6 * (U 0 j * Pt.1 + U 1 j * Pt.2) : ℤ) : ℝ) := by
          exact_mod_cast hPj.1
        have h2' : ((6 * (U 0 j * Pt.1 + U 1 j * Pt.2) : ℤ) : ℝ) ≤ ((L.q * (6 * L.kap.getD j 0 + 5) : ℤ) : ℝ) := by
          exact_mod_cast hPj.2
        push_cast at h1' h2'
        constructor <;> simp only <;> linarith)
      (by
        have h1' : ((L.q * (6 * L.kap.getD j 0 + 1) : ℤ) : ℝ) ≤ ((6 * (U 0 j * Pt'.1 + U 1 j * Pt'.2) : ℤ) : ℝ) := by
          exact_mod_cast hP'j.1
        have h2' : ((6 * (U 0 j * Pt'.1 + U 1 j * Pt'.2) : ℤ) : ℝ) ≤ ((L.q * (6 * L.kap.getD j 0 + 5) : ℤ) : ℝ) := by
          exact_mod_cast hP'j.2
        push_cast at h1' h2'
        constructor <;> simp only <;> linarith)
    have hd := dZ_strip6 (x j) (L.kap.getD j 0) (by
        rw [hxj, le_div_iff₀ hqr]; simp only [Q1, Q2] at a ⊢; nlinarith)
      (by rw [hxj, div_le_iff₀ hqr]; simp only [Q1, Q2] at b ⊢; nlinarith)
    linarith
  · simp

end Gen6

#print axioms Gen6.leaf_poly6
