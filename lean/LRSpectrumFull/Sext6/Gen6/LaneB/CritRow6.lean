import LRSpectrumFull.Sext6.Gen6.LaneB.Crit6
import LRSpectrumFull.Sext6.Gen6.LaneB.ListMatB
import LRSpectrumFull.Sext6.Gen6.LaneB.CritData6

/-!
# Lane B, n = 6: the 96 exported critical children land in `Exc6`   (2026-12-10)

For a row `r` of lane C's `crit6` export, `rowOK r` checks: the class is A/B/C, `perm` is injective on `Fin 6`,
signs are `±1`, `det U = ±1`, and `V · T_cls = bp'` with `V = det U · adj U` (= `U⁻¹`), `bp'[k][j] = sign j · bp[k][perm j]`.
`crit_row_sound`: if `v` lies in the real row span of `r.bp`, has no zero entry and is not lonely, then `Exc6 v`.
`crit6_all_ok`: every one of the 96 rows passes (kernel `decide`).
-/

namespace Gen6

open Gen6L Gen6L.CritData

def pf (r : CritRow) (i : Fin 6) : Fin 6 := ⟨r.perm.getD i 0 % 6, Nat.mod_lt _ (by norm_num)⟩
def sg (r : CritRow) (i : Fin 6) : ℤ := r.sign.getD i 0
def ue (r : CritRow) (k l : Fin 2) : ℤ := (r.U.getD k []).getD l 0
def dU (r : CritRow) : ℤ := ue r 0 0 * ue r 1 1 - ue r 0 1 * ue r 1 0
def VU (r : CritRow) : Fin 2 → Fin 2 → ℤ :=
  fun k l => dU r * (![![ue r 1 1, -ue r 0 1], ![-ue r 1 0, ue r 0 0]] k l)
def Tc (c : Char) : Fin 2 → Fin 6 → ℤ :=
  if c = 'A' then ![TA0, TE] else if c = 'B' then ![TB0, TE] else ![TC0, TC1]

def rowP (r : CritRow) : Prop :=
  (r.cls = 'A' ∨ r.cls = 'B' ∨ r.cls = 'C') ∧ (∀ i : Fin 6, sg r i = 1 ∨ sg r i = -1) ∧
  (∀ i j : Fin 6, pf r i = pf r j → i = j) ∧ dU r * dU r = 1 ∧
  ∀ k : Fin 2, ∀ j : Fin 6, VU r k 0 * Tc r.cls 0 j + VU r k 1 * Tc r.cls 1 j = sg r j * LM r.bp 2 6 k (pf r j)

instance (r : CritRow) : Decidable (rowP r) := by unfold rowP; infer_instance

def rowOK (r : CritRow) : Bool := decide (rowP r)

theorem crit6_all_ok : crit6.all rowOK = true := by decide

theorem crit_row_sound (r : CritRow) (hr : rowOK r = true) (v : Fin 6 → ℤ) (a : Fin 2 → ℝ)
    (hv : ∀ j, (v j : ℝ) = ∑ i, a i * (LM r.bp 2 6 i j : ℝ)) (hz : ∀ i, v i ≠ 0) (hNL : ¬ Lonely6 v) :
    Exc6 v := by
  obtain ⟨hc, hsg, hinj, -, hV⟩ := of_decide_eq_true hr
  let σ : Equiv.Perm (Fin 6) := Equiv.ofBijective (pf r) (Finite.injective_iff_bijective.mp (fun i j h => hinj i j h))
  have hσ : ∀ i, σ i = pf r i := fun i => rfl
  -- U⁻¹-twisted coefficients
  set a0 : ℝ := a 0 * VU r 0 0 + a 1 * VU r 1 0
  set a1 : ℝ := a 0 * VU r 0 1 + a 1 * VU r 1 1
  have hrow : ∀ i, ((sp v σ (sg r) i : ℤ) : ℝ) = a0 * Tc r.cls 0 i + a1 * Tc r.cls 1 i := by
    intro i
    have e0 := hV 0 i
    have e1 := hV 1 i
    have e0r : ((VU r 0 0 * Tc r.cls 0 i + VU r 0 1 * Tc r.cls 1 i : ℤ) : ℝ) =
        ((sg r i * LM r.bp 2 6 0 (pf r i) : ℤ) : ℝ) := by rw [e0]
    have e1r : ((VU r 1 0 * Tc r.cls 0 i + VU r 1 1 * Tc r.cls 1 i : ℤ) : ℝ) =
        ((sg r i * LM r.bp 2 6 1 (pf r i) : ℤ) : ℝ) := by rw [e1]
    push_cast at e0r e1r
    simp only [sp, hσ]
    push_cast
    rw [hv, Fin.sum_univ_two]
    simp only [a0, a1]
    linear_combination (-(a 0)) * e0r - (a 1) * e1r
  rcases hc with h | h | h
  · have hT : Tc r.cls = ![TA0, TE] := by simp [Tc, h]
    rw [hT] at hrow
    exact crit6_A v σ (sg r) hsg a0 a1 (fun i => by simpa using hrow i) hz hNL
  · have hT : Tc r.cls = ![TB0, TE] := by simp [Tc, h]
    rw [hT] at hrow
    exact crit6_B v σ (sg r) hsg a0 a1 (fun i => by simpa using hrow i) hz hNL
  · have hT : Tc r.cls = ![TC0, TC1] := by simp [Tc, h]
    rw [hT] at hrow
    exact crit6_C v σ (sg r) hsg a0 a1 (fun i => by simpa using hrow i) hz hNL

/-- Any export row with the given leaf rows `bp`: membership form used by the top level. -/
theorem crit_export_sound (r : CritRow) (hr : r ∈ crit6) (v : Fin 6 → ℤ) (a : Fin 2 → ℝ)
    (hv : ∀ j, (v j : ℝ) = ∑ i, a i * (LM r.bp 2 6 i j : ℝ)) (hz : ∀ i, v i ≠ 0) (hNL : ¬ Lonely6 v) :
    Exc6 v :=
  crit_row_sound r (List.all_eq_true.1 crit6_all_ok r hr) v a hv hz hNL

end Gen6

#print axioms Gen6.crit6_all_ok
#print axioms Gen6.crit_row_sound
#print axioms Gen6.crit_export_sound
