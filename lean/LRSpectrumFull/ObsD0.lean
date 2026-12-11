/-
# Obstructions paper, Lemma D0 (deletion and dilation)

Source: `paper/obstructions/main.tex`, Lemma `lem:D0`.
(a) `ML (V \ v) >= ML V` for a vector with at least two entries;
(b) `ML (c V) = ML V` for an integer `c >= 1`.
A multiset is modelled as a tuple `Fin (k+2) -> Z`; deleting the entry `j` is
`fun w => v (j.succAbove w)` (as in `ML_dedup`).  No `sorry`.

Note: `Delta2MLScale` (which has `ML_scale_int`) is stale in the build tree, so (b) is
reproved here with the same argument rather than importing it.
-/
import LRSpectrumFull.Delta2Boundary
import LRSpectrumFull.CoveringWitness

namespace LRSpectrumFull

/-- (a), pointwise: deleting an entry can only raise the gap. -/
theorem gap_delete_ge {k : ℕ} (v : Fin (k + 2) → ℤ) (j : Fin (k + 2)) (t : ℝ) :
    gap v t ≤ gap (fun w => v (j.succAbove w)) t :=
  le_gap _ t _ (fun w => gap_le v t (j.succAbove w))

/-- **Lemma D0 (a).** `ML (V \ v) >= ML V`. -/
theorem ML_delete_ge {k : ℕ} (v : Fin (k + 2) → ℤ) (j : Fin (k + 2)) :
    ML v ≤ ML (fun w => v (j.succAbove w)) := by
  unfold ML
  apply csSup_le (Set.range_nonempty _)
  rintro y ⟨t, rfl⟩
  exact (gap_delete_ge v j t).trans (gap_le_ML _ t)

theorem gap_smul_pos {k : ℕ} (c : ℤ) (v : Fin (k + 1) → ℤ) (t : ℝ) :
    gap (fun i => c * v i) t = gap v ((c : ℝ) * t) := by
  unfold gap
  refine congrArg _ (funext fun i => ?_)
  congr 1
  push_cast
  ring

/-- **Lemma D0 (b).** `ML (c V) = ML V` for an integer `c >= 1`. -/
theorem ML_smul_pos {k : ℕ} (c : ℤ) (hc : 1 ≤ c) (v : Fin (k + 1) → ℤ) :
    ML (fun i => c * v i) = ML v := by
  have hcR : (c : ℝ) ≠ 0 := by
    have : (0 : ℤ) < c := by omega
    exact_mod_cast this.ne'
  have hrange : Set.range (gap (fun i => c * v i)) = Set.range (gap v) := by
    ext y
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨(c : ℝ) * t, (gap_smul_pos c v t).symm⟩
    · rintro ⟨s, rfl⟩
      refine ⟨s / (c : ℝ), ?_⟩
      rw [gap_smul_pos c v (s / (c : ℝ)), mul_div_cancel₀ s hcR]
  unfold ML
  rw [hrange]

#print axioms ML_delete_ge
#print axioms ML_smul_pos

end LRSpectrumFull
