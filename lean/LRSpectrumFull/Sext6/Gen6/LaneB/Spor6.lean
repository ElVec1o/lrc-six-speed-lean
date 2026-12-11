import LRSpectrumFull.L5WP1.BoxNT

/-!
# Lane B, n = 6: the nine sporadic found lines have `ML < 1/6`   (2026-12-10)

Upper bound `ML ≤ pn/pd` (`pn/pd` = the exact value, attained at a rational time, see `laneB/chain6.py`) by a decide-checked
cover chain (`L5W.chainOK`, `L5W.chainOK_spec`, which are generic in the speed list); six-speed wrapper `ml6_le_of_chain`.
-/

namespace Gen6L

open LRSpectrumFull L5W

def v6 (l : List ℕ) : Fin 6 → ℤ := fun i => ((l.getD i 0 : ℕ) : ℤ)

theorem ml6_le_of_chain (a b c d e f pn pd L : ℕ) (ch : List (ℕ × ℕ)) (hpd : 0 < pd) (hL : 0 < L)
    (h : chainOK [a, b, c, d, e, f] pn pd L 0 ch (pd * L) = true) :
    ML (v6 [a, b, c, d, e, f]) ≤ (pn : ℝ) / pd := by
  unfold ML
  apply csSup_le (Set.range_nonempty _)
  rintro y ⟨t, rfl⟩
  have hP : (0 : ℝ) < pd := by exact_mod_cast hpd
  have hLr : (0 : ℝ) < L := by exact_mod_cast hL
  have hPL : (0 : ℝ) < (pd : ℝ) * L := mul_pos hP hLr
  have hinv : ∀ x : ℝ, 0 ≤ x → x ≤ ((0 : ℕ) : ℝ) →
      ∃ w ∈ [a, b, c, d, e, f], nearestIntDist ((w : ℝ) * (x / (pd * L))) ≤ (pn : ℝ) / pd := by
    intro x hx0 hx
    have hx' : x = 0 := le_antisymm (by simpa using hx) hx0
    refine ⟨a, by simp, ?_⟩
    rw [hx']
    simp only [zero_div, mul_zero]
    have : nearestIntDist 0 = 0 := by
      have := nearestIntDist_intCast 0
      simpa using this
    rw [this]; positivity
  have hcov := chainOK_spec [a, b, c, d, e, f] pn pd L hpd ch 0 (pd * L) h hinv
  have hu0 : 0 ≤ t - ⌊t⌋ := Int.fract_nonneg t
  have hu1 : t - ⌊t⌋ < 1 := Int.fract_lt_one t
  obtain ⟨w, hw, hwle⟩ := hcov (((pd * L : ℕ) : ℝ) * (t - ⌊t⌋)) (by positivity)
    (by push_cast; nlinarith)
  have hxu : ((((pd * L : ℕ) : ℝ) * (t - ⌊t⌋)) / (pd * L)) = t - ⌊t⌋ := by
    push_cast; field_simp
  rw [hxu] at hwle
  have gi : ∀ i : Fin 6, nearestIntDist (((v6 [a, b, c, d, e, f] i : ℤ) : ℝ) * (t - ⌊t⌋)) ≤ (pn : ℝ) / pd →
      gap (v6 [a, b, c, d, e, f]) t ≤ (pn : ℝ) / pd := fun i hi => by
    refine le_trans (gap_le _ t i) ?_
    have e : ((v6 [a, b, c, d, e, f] i : ℤ) : ℝ) * t = ((v6 [a, b, c, d, e, f] i : ℤ) : ℝ) * (t - ⌊t⌋) +
      ((v6 [a, b, c, d, e, f] i * ⌊t⌋ : ℤ) : ℝ) := by push_cast; ring
    rw [e, nearestIntDist_add_int]; exact hi
  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
  · exact gi 0 (by simpa [v6] using hwle)
  · exact gi 1 (by simpa [v6] using hwle)
  · exact gi 2 (by simpa [v6] using hwle)
  · exact gi 3 (by simpa [v6] using hwle)
  · exact gi 4 (by simpa [v6] using hwle)
  · exact gi 5 (by simpa [v6] using hwle)

theorem spor6_1 : ML (v6 [1,2,3,5,8,18]) < 1 / 6 := by
  refine lt_of_le_of_lt (ml6_le_of_chain 1 2 3 5 8 18 3 19 360 [(1,0),(18,3),(5,1),(8,2),(18,5),(3,1),(5,2),(2,1),(5,3),(3,2),(18,13),(8,6),(5,4),(18,15),(1,1)] (by norm_num) (by norm_num) (by decide +kernel)) (by norm_num)

theorem spor6_2 : ML (v6 [1,2,5,6,7,8]) < 1 / 6 := by
  refine lt_of_le_of_lt (ml6_le_of_chain 1 2 5 6 7 8 2 13 840 [(1,0),(6,1),(5,1),(8,2),(7,2),(6,2),(8,3),(5,2),(2,1),(5,3),(8,5),(6,4),(7,5),(8,6),(5,4),(6,5),(1,1)] (by norm_num) (by norm_num) (by decide +kernel)) (by norm_num)

theorem spor6_3 : ML (v6 [1,3,4,5,7,24]) < 1 / 6 := by
  refine lt_of_le_of_lt (ml6_le_of_chain 1 3 4 5 7 24 5 31 840 [(1,0),(24,4),(5,1),(4,1),(3,1),(5,2),(7,3),(24,11),(4,2),(24,13),(7,4),(5,3),(3,2),(4,3),(5,4),(24,20),(1,1)] (by norm_num) (by norm_num) (by decide +kernel)) (by norm_num)

theorem spor6_4 : ML (v6 [1,3,4,5,18,46]) < 1 / 6 := by
  refine lt_of_le_of_lt (ml6_le_of_chain 1 3 4 5 18 46 4 25 4140 [(1,0),(18,3),(5,1),(4,1),(3,1),(5,2),(46,20),(18,8),(46,21),(4,2),(46,25),(18,10),(46,26),(5,3),(3,2),(4,3),(5,4),(18,15),(1,1)] (by norm_num) (by norm_num) (by decide +kernel)) (by norm_num)

theorem spor6_5 : ML (v6 [1,4,5,6,7,22]) < 1 / 6 := by
  refine lt_of_le_of_lt (ml6_le_of_chain 1 4 5 6 7 22 2 13 4620 [(1,0),(6,1),(5,1),(4,1),(7,2),(6,2),(22,8),(5,2),(7,3),(22,10),(4,2),(22,12),(7,4),(5,3),(22,14),(6,4),(7,5),(4,3),(5,4),(6,5),(1,1)] (by norm_num) (by norm_num) (by decide +kernel)) (by norm_num)

theorem spor6_6 : ML (v6 [1,4,5,6,7,33]) < 1 / 6 := by
  refine lt_of_le_of_lt (ml6_le_of_chain 1 4 5 6 7 33 6 37 4620 [(1,0),(6,1),(5,1),(4,1),(7,2),(6,2),(33,12),(5,2),(7,3),(33,15),(4,2),(33,18),(7,4),(5,3),(33,21),(6,4),(7,5),(4,3),(5,4),(6,5),(1,1)] (by norm_num) (by norm_num) (by decide +kernel)) (by norm_num)

theorem spor6_7 : ML (v6 [2,3,5,6,8,11]) < 1 / 6 := by
  refine lt_of_le_of_lt (ml6_le_of_chain 2 3 5 6 8 11 3 19 1320 [(2,0),(11,1),(8,1),(6,1),(5,1),(8,2),(11,3),(3,1),(5,2),(2,1),(5,3),(3,2),(11,8),(8,6),(5,4),(6,5),(8,7),(11,10),(2,2)] (by norm_num) (by norm_num) (by decide +kernel)) (by norm_num)

theorem spor6_8 : ML (v6 [2,5,6,7,8,11]) < 1 / 6 := by
  refine lt_of_le_of_lt (ml6_le_of_chain 2 5 6 7 8 11 3 19 9240 [(2,0),(11,1),(8,1),(6,1),(5,1),(8,2),(7,2),(6,2),(8,3),(5,2),(2,1),(5,3),(11,7),(6,4),(7,5),(8,6),(5,4),(6,5),(8,7),(11,10),(2,2)] (by norm_num) (by norm_num) (by decide +kernel)) (by norm_num)

theorem spor6_9 : ML (v6 [2,5,6,8,10,11]) < 1 / 6 := by
  refine lt_of_le_of_lt (ml6_le_of_chain 2 5 6 8 10 11 2 13 1320 [(2,0),(11,1),(10,1),(8,1),(6,1),(5,1),(8,2),(11,3),(10,3),(6,2),(8,3),(5,2),(2,1),(5,3),(11,7),(6,4),(10,7),(11,8),(8,6),(5,4),(6,5),(8,7),(10,9),(11,10),(2,2)] (by norm_num) (by norm_num) (by decide +kernel)) (by norm_num)

end Gen6L

#print axioms Gen6L.spor6_1
#print axioms Gen6L.spor6_2
#print axioms Gen6L.spor6_3
#print axioms Gen6L.spor6_4
#print axioms Gen6L.spor6_5
#print axioms Gen6L.spor6_6
#print axioms Gen6L.spor6_7
#print axioms Gen6L.spor6_8
#print axioms Gen6L.spor6_9
