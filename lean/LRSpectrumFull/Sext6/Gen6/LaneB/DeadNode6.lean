import LRSpectrumFull.Sext6.Gen6.LaneB.NodeSetup6
import LRSpectrumFull.Sext6.Gen6.LaneB.DeadGen

/-! # Lane B, n = 6, step 2: dead (S+) children of a depth-3 node ⇒ lonely   (2026-12-10) -/

namespace Gen6

open Matrix

theorem dead_node6 (R : Rep6) (hR : repDataOK R = true) (v : Fin 6 → ℤ) (hv : v ≠ 0) (hs : ℕ → Fin 6 → ℤ)
    (hF : Gen5.Flag.IsFlag v hs) (h0 : hs 0 = LV R.h1 6) (h1 : hs 1 = LV R.h2 6)
    (N4 : Int) (P : Node3)
    (hP : node3DataOK R [(LM R.b 4 6 *ᵥ hs 2) 0, (LM R.b 4 6 *ᵥ hs 2) 1, (LM R.b 4 6 *ᵥ hs 2) 2,
      (LM R.b 4 6 *ᵥ hs 2) 3] N4 P = true) (tau : List Int)
    (hd : deadOK lvlNode P.b (rows3 P.adj) P.wn
      [(LM P.b 3 6 *ᵥ hs 3) 0, (LM P.b 3 6 *ᵥ hs 3) 1, (LM P.b 3 6 *ᵥ hs 3) 2] tau
      (quad P.adj [(LM P.b 3 6 *ᵥ hs 3) 0, (LM P.b 3 6 *ᵥ hs 3) 1, (LM P.b 3 6 *ᵥ hs 3) 2]) = true) :
    ∃ t : ℝ, ∀ j, (1 : ℝ) / 6 ≤ Gen5.Flag.dZ ((v j : ℝ) * t) := by
  obtain ⟨b0, b1, b2, hb3, l0, l1, l2, hBort, hG, hgl, hPadj, hPD, hPD0, hwn⟩ :=
    node_setup6 R hR hs h0 h1 N4 P hP
  have hD : 0 < (LM P.b 3 6 * (LM P.b 3 6)ᵀ).det := by
    rw [hG, det_fin_three]; rw [hPD, hgl] at hPD0; simp [det3] at hPD0 ⊢; linarith
  simp only [deadOK, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range, forceI_eq,
    decide_eq_true_eq] at hd
  obtain ⟨⟨hlt, hmod⟩, hj⟩ := hd
  simp only [List.length_cons, List.length_nil] at hlt
  obtain ⟨t0, t1, t2, rfl⟩ := List.length_eq_three.1 hlt
  have hcolL : ∀ j : ℕ, col P.b j = [b0.getD j 0, b1.getD j 0, b2.getD j 0] := by intro j; simp [hb3, col]
  have hLM : ∀ (i : Fin 3) (j : Fin 6), LM P.b 3 6 i j = ![b0.getD j 0, b1.getD j 0, b2.getD j 0] i := by
    intro i j; fin_cases i <;> simp [LM, hb3]
  -- the generic S+ lemma at k = 2, m = 3, s = 6, pn = pd = 3
  have htail : ∑ i ∈ Finset.Ico (2 + 2) (6 - 1), 1 / (4 * Gen5.Flag.mm hs i) ≤
      ((3 : ℤ) : ℝ) / (3 * ((3 : ℤ) : ℝ)) / Gen5.Flag.mm hs (2 + 1) := by
    rw [show Finset.Ico (2 + 2) (6 - 1) = {4} by decide, Finset.sum_singleton]
    have hkz := Gen5.Flag.kz_step v hs hF 3 (by norm_num)
    have hm3 := Gen5.Flag.mm_pos v hs hF 3 (by norm_num)
    have hm4 := Gen5.Flag.mm_pos v hs hF 4 (by norm_num)
    rw [div_le_div_iff₀ (by linarith) hm3]; norm_num; nlinarith
  refine Gen5.Flag.dead_gen v hv hs hF 2 3 (by norm_num) (by norm_num) (LM P.b 3 6) hBort hD 6 (by norm_num)
    3 3 (by norm_num) (by norm_num) htail ![t0, t1, t2] ?_ ?_
  · have e : (LM P.b 3 6 *ᵥ hs (2 + 1)) ⬝ᵥ ![t0, t1, t2] =
        dot [(LM P.b 3 6 *ᵥ hs 3) 0, (LM P.b 3 6 *ᵥ hs 3) 1, (LM P.b 3 6 *ᵥ hs 3) 2] [t0, t1, t2] := by
      simp [dot, dotProduct, Fin.sum_univ_three]; ring
    rw [e]; exact hmod
  · intro j
    obtain ⟨hd1, hd2⟩ := hj j j.2
    generalize hz : LM P.b 3 6 *ᵥ hs 3 = z at hd1 hd2 ⊢
    simp only [show Gen5.P40 = P40 from rfl]
    rw [hwn] at hd2
    rw [hPadj, hgl] at hd2
    have ej : (j : ℕ) < (List.range 6).length := by simp
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range j.2, Option.map_some,
      Option.getD_some] at hd2
    rw [hcolL] at hd1 hd2
    rw [hG, adjugate_fin_three]
    simp only [hLM]
    have hd : Gen5.dist ((![t0, t1, t2] : Fin 3 → ℤ) ⬝ᵥ fun i => ![b0.getD j 0, b1.getD j 0, b2.getD j 0] i) P40 =
        dist (dot [t0, t1, t2] [b0.getD j 0, b1.getD j 0, b2.getD j 0]) P40 := by
      simp [dot, dotProduct, Fin.sum_univ_three, Gen5.dist, dist]; ring_nf
    refine ⟨by rw [hd]; simpa using hd1, ?_⟩
    rw [hd]
    generalize dist (dot [t0, t1, t2] [b0.getD j 0, b1.getD j 0, b2.getD j 0]) P40 = dd at hd2 ⊢
    generalize P40 = PP at hd2 ⊢
    generalize b0.getD j 0 = x0 at hd2 ⊢
    generalize b1.getD j 0 = x1 at hd2 ⊢
    generalize b2.getD j 0 = x2 at hd2 ⊢
    generalize dot b0 b0 = g00 at hd2 ⊢
    generalize dot b0 b1 = g01 at hd2 ⊢
    generalize dot b0 b2 = g02 at hd2 ⊢
    generalize dot b1 b0 = g10 at hd2 ⊢
    generalize dot b1 b1 = g11 at hd2 ⊢
    generalize dot b1 b2 = g12 at hd2 ⊢
    generalize dot b2 b0 = g20 at hd2 ⊢
    generalize dot b2 b1 = g21 at hd2 ⊢
    generalize dot b2 b2 = g22 at hd2 ⊢
    simp only [quad, adj3, matVec, dot, rows3, lvlNode, List.length_cons, List.length_nil, List.range_succ, List.range_zero, List.map_cons, List.map_nil, List.nil_append, List.cons_append, List.drop, List.take] at hd2
    norm_num at hd2
    simp only [dotProduct, mulVec, Fin.sum_univ_three, adjugate_fin_three, of_apply, cons_val', cons_val_zero, cons_val_one, cons_val_two, empty_val', cons_val_fin_one, head_cons, Nat.cast_ofNat, vecHead, vecTail, Function.comp_apply, Fin.succ_zero_eq_one, Fin.succ_one_eq_two] at ⊢
    linear_combination hd2

end Gen6

#print axioms Gen6.dead_node6
