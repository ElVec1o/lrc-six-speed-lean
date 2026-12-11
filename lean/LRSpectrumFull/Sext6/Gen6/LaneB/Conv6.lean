import LRSpectrumFull.Sext6.Gen6.LaneB.LeafExc6

/-!
# Lane B, n = 6: `Gen5.Flag.dZ` ↔ `nearestIntDist`, `Lonely6` forms, and the single `Adm6`   (2026-12-10)

Proposed single admissibility predicate for n = 6: `Gen6.Adm6 v := (∀ i, v i ≠ 0) ∧ ∀ i j, i ≠ j → |v i| ≠ |v j|`
(defined in LeafExc6.lean; same shape as Gen5 `Adm5`).
-/

namespace Gen6

open Gen6L LRSpectrumFull

theorem dZ_eq_nearestIntDist : Gen5.Flag.dZ = nearestIntDist := by
  funext x; rfl

theorem lonely6_iff_dZ (v : Fin 6 → ℤ) :
    Lonely6 v ↔ ∃ t : ℝ, ∀ j, (1 : ℝ) / 6 ≤ Gen5.Flag.dZ ((v j : ℝ) * t) := by
  rw [dZ_eq_nearestIntDist]; rfl

theorem not_lonely6_dZ {v : Fin 6 → ℤ} (h : ¬ Lonely6 v) :
    ¬ ∃ t : ℝ, ∀ j, (1 : ℝ) / 6 ≤ Gen5.Flag.dZ ((v j : ℝ) * t) := (lonely6_iff_dZ v).not.1 h

theorem adm6_ne_zero {v : Fin 6 → ℤ} (h : Adm6 v) : v ≠ 0 := fun h0 => h.1 0 (by rw [h0]; rfl)

end Gen6

#print axioms Gen6.lonely6_iff_dZ
#print axioms Gen6.not_lonely6_dZ
