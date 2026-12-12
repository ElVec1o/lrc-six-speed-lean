import LRSpectrumFull.Sext6.Gen6.LaneB.Spor6

/-! # Lane B, n = 6: exact ML of the nine sporadic lines (time-witness lower bound + cover chain)   (2026-12-10) -/

namespace Gen6L

open LRSpectrumFull L5W

theorem ml6_ge_of_low (a b c d e f pn pd x q : ℕ) (hpd : 0 < pd)
    (h : lowOK pn pd x q [a, b, c, d, e, f] = true) :
    (pn : ℝ) / pd ≤ ML (v6 [a, b, c, d, e, f]) := by
  unfold lowOK at h
  rw [Bool.and_eq_true] at h
  obtain ⟨hq, hall⟩ := h
  have hq' : 0 < q := by rw [Nat.blt_eq] at hq; exact hq
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true, Bool.and_true] at hall
  obtain ⟨k0, k1, k2, k3, k4, k5⟩ := hall
  have hle : (pn : ℝ) / pd ≤ gap (v6 [a, b, c, d, e, f]) ((x : ℝ) / q) := by
    apply le_gap
    intro i
    fin_cases i
    · simpa [v6] using okC_real hq' hpd k0
    · simpa [v6] using okC_real hq' hpd k1
    · simpa [v6] using okC_real hq' hpd k2
    · simpa [v6] using okC_real hq' hpd k3
    · simpa [v6] using okC_real hq' hpd k4
    · simpa [v6] using okC_real hq' hpd k5
  exact hle.trans (le_csSup (bddAbove_range_gap _) ⟨_, rfl⟩)

theorem spor6_val_1 : ML (v6 [1,2,3,5,8,18]) = (3 : ℝ) / 19 := by
  apply le_antisymm
  · exact_mod_cast ml6_le_of_chain 1 2 3 5 8 18 3 19 360 [(1,0),(18,3),(5,1),(8,2),(18,5),(3,1),(5,2),(2,1),(5,3),(3,2),(18,13),(8,6),(5,4),(18,15),(1,1)] (by norm_num) (by norm_num) (by decide +kernel)
  · exact_mod_cast ml6_ge_of_low 1 2 3 5 8 18 3 19 3 19 (by norm_num) (by decide +kernel)

theorem spor6_val_2 : ML (v6 [1,2,5,6,7,8]) = (2 : ℝ) / 13 := by
  apply le_antisymm
  · exact_mod_cast ml6_le_of_chain 1 2 5 6 7 8 2 13 840 [(1,0),(6,1),(5,1),(8,2),(7,2),(6,2),(8,3),(5,2),(2,1),(5,3),(8,5),(6,4),(7,5),(8,6),(5,4),(6,5),(1,1)] (by norm_num) (by norm_num) (by decide +kernel)
  · exact_mod_cast ml6_ge_of_low 1 2 5 6 7 8 2 13 3 13 (by norm_num) (by decide +kernel)

theorem spor6_val_3 : ML (v6 [1,3,4,5,7,24]) = (5 : ℝ) / 31 := by
  apply le_antisymm
  · exact_mod_cast ml6_le_of_chain 1 3 4 5 7 24 5 31 840 [(1,0),(24,4),(5,1),(4,1),(3,1),(5,2),(7,3),(24,11),(4,2),(24,13),(7,4),(5,3),(3,2),(4,3),(5,4),(24,20),(1,1)] (by norm_num) (by norm_num) (by decide +kernel)
  · exact_mod_cast ml6_ge_of_low 1 3 4 5 7 24 5 31 14 31 (by norm_num) (by decide +kernel)

theorem spor6_val_4 : ML (v6 [1,3,4,5,18,46]) = (4 : ℝ) / 25 := by
  apply le_antisymm
  · exact_mod_cast ml6_le_of_chain 1 3 4 5 18 46 4 25 4140 [(1,0),(18,3),(5,1),(4,1),(3,1),(5,2),(46,20),(18,8),(46,21),(4,2),(46,25),(18,10),(46,26),(5,3),(3,2),(4,3),(5,4),(18,15),(1,1)] (by norm_num) (by norm_num) (by decide +kernel)
  · exact_mod_cast ml6_ge_of_low 1 3 4 5 18 46 4 25 23 50 (by norm_num) (by decide +kernel)

theorem spor6_val_5 : ML (v6 [1,4,5,6,7,22]) = (2 : ℝ) / 13 := by
  apply le_antisymm
  · exact_mod_cast ml6_le_of_chain 1 4 5 6 7 22 2 13 4620 [(1,0),(6,1),(5,1),(4,1),(7,2),(6,2),(22,8),(5,2),(7,3),(22,10),(4,2),(22,12),(7,4),(5,3),(22,14),(6,4),(7,5),(4,3),(5,4),(6,5),(1,1)] (by norm_num) (by norm_num) (by decide +kernel)
  · exact_mod_cast ml6_ge_of_low 1 4 5 6 7 22 2 13 4 13 (by norm_num) (by decide +kernel)

theorem spor6_val_6 : ML (v6 [1,4,5,6,7,33]) = (6 : ℝ) / 37 := by
  apply le_antisymm
  · exact_mod_cast ml6_le_of_chain 1 4 5 6 7 33 6 37 4620 [(1,0),(6,1),(5,1),(4,1),(7,2),(6,2),(33,12),(5,2),(7,3),(33,15),(4,2),(33,18),(7,4),(5,3),(33,21),(6,4),(7,5),(4,3),(5,4),(6,5),(1,1)] (by norm_num) (by norm_num) (by decide +kernel)
  · exact_mod_cast ml6_ge_of_low 1 4 5 6 7 33 6 37 17 37 (by norm_num) (by decide +kernel)

theorem spor6_val_7 : ML (v6 [2,3,5,6,8,11]) = (3 : ℝ) / 19 := by
  apply le_antisymm
  · exact_mod_cast ml6_le_of_chain 2 3 5 6 8 11 3 19 1320 [(2,0),(11,1),(8,1),(6,1),(5,1),(8,2),(11,3),(3,1),(5,2),(2,1),(5,3),(3,2),(11,8),(8,6),(5,4),(6,5),(8,7),(11,10),(2,2)] (by norm_num) (by norm_num) (by decide +kernel)
  · exact_mod_cast ml6_ge_of_low 2 3 5 6 8 11 3 19 2 19 (by norm_num) (by decide +kernel)

theorem spor6_val_8 : ML (v6 [2,5,6,7,8,11]) = (3 : ℝ) / 19 := by
  apply le_antisymm
  · exact_mod_cast ml6_le_of_chain 2 5 6 7 8 11 3 19 9240 [(2,0),(11,1),(8,1),(6,1),(5,1),(8,2),(7,2),(6,2),(8,3),(5,2),(2,1),(5,3),(11,7),(6,4),(7,5),(8,6),(5,4),(6,5),(8,7),(11,10),(2,2)] (by norm_num) (by norm_num) (by decide +kernel)
  · exact_mod_cast ml6_ge_of_low 2 5 6 7 8 11 3 19 2 19 (by norm_num) (by decide +kernel)

theorem spor6_val_9 : ML (v6 [2,5,6,8,10,11]) = (2 : ℝ) / 13 := by
  apply le_antisymm
  · exact_mod_cast ml6_le_of_chain 2 5 6 8 10 11 2 13 1320 [(2,0),(11,1),(10,1),(8,1),(6,1),(5,1),(8,2),(11,3),(10,3),(6,2),(8,3),(5,2),(2,1),(5,3),(11,7),(6,4),(10,7),(11,8),(8,6),(5,4),(6,5),(8,7),(10,9),(11,10),(2,2)] (by norm_num) (by norm_num) (by decide +kernel)
  · exact_mod_cast ml6_ge_of_low 2 5 6 8 10 11 2 13 1 13 (by norm_num) (by decide +kernel)

end Gen6L

#print axioms Gen6L.spor6_val_1
#print axioms Gen6L.spor6_val_2
#print axioms Gen6L.spor6_val_3
#print axioms Gen6L.spor6_val_4
#print axioms Gen6L.spor6_val_5
#print axioms Gen6L.spor6_val_6
#print axioms Gen6L.spor6_val_7
#print axioms Gen6L.spor6_val_8
#print axioms Gen6L.spor6_val_9
