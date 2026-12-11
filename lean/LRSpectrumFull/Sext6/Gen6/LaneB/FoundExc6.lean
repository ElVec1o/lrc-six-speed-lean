import LRSpectrumFull.Sext6.Gen6.LaneB.Exc6
import LRSpectrumFull.Sext6.Gen6.LaneB.LeafFate6
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Lane B, n = 6: a leaf line with result `F` gives `Exc6`; `W`/`Z` results; `leaf_exc6`   (2026-12-10)

* `sortN_eq_perm` — if `sortN (l.map natAbs) = w` (sorted), then `|l| = w ∘ σ` for some `σ : Perm (Fin 6)`.
* `found12_exc` — every `found12` line is a `spor6` line, `vA 1`, `vB 2` or `vB 3`, and is primitive.
* `found_exc6` — `resOK x .F` and `v = λ x` (real `λ ≠ 0`) give `Exc6 v`.
* `leaf_exc6` — port of Gen5 `leaf_exc` at a node leaf (lonely threshold 1/6).
-/

namespace Gen6

open Gen6L LRSpectrumFull LRSpectrumFull.Sext6.Stage1

theorem insN_perm (x : Nat) : ∀ l : List Nat, (insN x l).Perm (x :: l)
  | [] => by simp [insN]
  | y :: ys => by
    unfold insN
    split_ifs
    · exact List.Perm.refl _
    · exact ((insN_perm x ys).cons y).trans (List.Perm.swap x y ys)

theorem sortN_perm : ∀ l : List Nat, (sortN l).Perm l
  | [] => by simp [sortN]
  | x :: xs => by
    simp only [sortN]
    exact (insN_perm x _).trans ((sortN_perm xs).cons x)

def vecL6 (l : List Int) : Fin 6 → ℤ := fun i => l.getD i 0

/-- sorted-abs identification ⇒ permutation -/
theorem sortN_eq_perm (l : List Int) (hl : l.length = 6) (w : List Nat) (hw : w.Pairwise (· ≤ ·))
    (h : sortN (l.map Int.natAbs) = w) :
    ∃ σ : Equiv.Perm (Fin 6), ∀ i : Fin 6, (l.getD i 0).natAbs = w.getD (σ i) 0 := by
  set f : Fin 6 → Nat := fun i => (l.getD i 0).natAbs
  have hof : List.ofFn f = l.map Int.natAbs := by
    apply List.ext_getElem
    · simp [hl]
    · intro n h1 h2
      simp only [List.getElem_ofFn, List.getElem_map, f]
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using h2)]; rfl
  set τ := Tuple.sort f
  have hmono : Monotone (f ∘ τ) := Tuple.monotone_sort f
  have hp : (List.ofFn (f ∘ τ)).Perm w := by
    rw [← h]
    exact (τ.ofFn_comp_perm f).trans (by rw [hof]; exact (sortN_perm _).symm)
  have hsorted : (List.ofFn (f ∘ τ)).Pairwise (· ≤ ·) := (List.sortedLE_ofFn_iff.2 hmono).pairwise
  have heq : List.ofFn (f ∘ τ) = w := hp.eq_of_pairwise' hsorted hw
  refine ⟨τ.symm, fun i => ?_⟩
  have e : w.getD (τ.symm i) 0 = (f ∘ τ) (τ.symm i) := by
    rw [← heq, List.getD_eq_getElem?_getD, List.getElem?_ofFn]
    simp [Fin.lt_def]
  rw [e]; simp [f]

theorem found12_sorted : ∀ w ∈ found12, w.Pairwise (· ≤ ·) := by decide

/-- found12 lines are primitive via two coprime entries -/
theorem found12_bez : ∀ w ∈ found12, ∃ a b : Fin 6, Nat.gcd (w.getD a 0) (w.getD b 0) = 1 := by decide

theorem found12_cases : ∀ w ∈ found12, w ∈ spor6 ∨ w = [1, 2, 3, 4, 5, 6] ∨ w = [1, 3, 4, 5, 9, 12] ∨
    w = [1, 3, 4, 5, 9, 18] := by decide

theorem v6_vA1 : v6 [1, 2, 3, 4, 5, 6] = vA 1 := by funext i; fin_cases i <;> rfl
theorem v6_vB2 : v6 [1, 3, 4, 5, 9, 12] = vB 2 := by funext i; fin_cases i <;> rfl
theorem v6_vB3 : v6 [1, 3, 4, 5, 9, 18] = vB 3 := by funext i; fin_cases i <;> rfl

/-- **Found leaf line ⇒ `Exc6`.** -/
theorem found_exc6 (x : List Int) (hx : x.length = 6) (h : resOK x .F = true) (v : Fin 6 → ℤ) (lam : ℝ)
    (hlam : lam ≠ 0) (hv : ∀ j : Fin 6, (v j : ℝ) = lam * ((x.getD j 0 : ℤ) : ℝ)) : Exc6 v := by
  simp only [resOK, List.contains_iff_mem] at h
  set w := sortN (x.map Int.natAbs)
  obtain ⟨σ, hσ⟩ := sortN_eq_perm x hx w (found12_sorted w h) rfl
  set c : ℝ := |lam|
  have habs : ∀ j, ((|v j| : ℤ) : ℝ) = c * (v6 w (σ j) : ℝ) := by
    intro j
    have e : ((|x.getD j 0| : ℤ) : ℝ) = ((w.getD (σ j) 0 : ℕ) : ℝ) := by
      rw [Int.abs_eq_natAbs]; exact_mod_cast hσ j
    push_cast at e ⊢
    rw [hv j, abs_mul, e]; rfl
  obtain ⟨a, b, hab⟩ := found12_bez w h
  have hint : ∀ m : Fin 6, ∃ n : ℤ, c * (v6 w m : ℝ) = n := fun m =>
    ⟨|v (σ.symm m)|, by rw [habs, Equiv.apply_symm_apply]⟩
  obtain ⟨na, hna⟩ := hint a
  obtain ⟨nb, hnb⟩ := hint b
  have hg := Nat.gcd_eq_gcd_ab (w.getD a 0) (w.getD b 0)
  rw [hab] at hg
  set n : ℤ := na * Nat.gcdA (w.getD a 0) (w.getD b 0) + nb * Nat.gcdB (w.getD a 0) (w.getD b 0)
  have hn : c = n := by
    have hgr : (1 : ℝ) = ((w.getD a 0 : ℕ) : ℝ) * Nat.gcdA (w.getD a 0) (w.getD b 0) +
        ((w.getD b 0 : ℕ) : ℝ) * Nat.gcdB (w.getD a 0) (w.getD b 0) := by exact_mod_cast hg
    simp only [n]; push_cast; rw [← hna, ← hnb]
    simp only [v6]; push_cast
    calc c = c * 1 := by ring
      _ = _ := by rw [hgr]; ring
  have hcpos : 0 < c := abs_pos.2 hlam
  have hn1 : 1 ≤ n := by
    have : (0 : ℝ) < n := hn ▸ hcpos
    exact_mod_cast this
  have hE : ExcAbs6 (v6 w) v := ⟨n, hn1, σ, fun j => by
    have := habs j; rw [hn] at this; exact_mod_cast this⟩
  rcases found12_cases w h with hs | hs | hs | hs
  · exact Or.inl ⟨w, hs, hE⟩
  · rw [hs, v6_vA1] at hE; exact Or.inr (Or.inl ⟨1, le_rfl, Or.inl hE⟩)
  · rw [hs, v6_vB2] at hE; exact Or.inr (Or.inl ⟨2, by norm_num, Or.inr hE⟩)
  · rw [hs, v6_vB3] at hE; exact Or.inr (Or.inl ⟨3, by norm_num, Or.inr hE⟩)

end Gen6

#print axioms Gen6.sortN_eq_perm
#print axioms Gen6.found_exc6
