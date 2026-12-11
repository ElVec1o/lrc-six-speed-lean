import LRSpectrumFull.Sext6.Gen5.Alive

/-!
# Gen5: sorting by a permutation supported on a set of positions (for the U normal form)   (2026-12-10)

`exists_sorting_perm`: for injective positions `js : Fin m → Fin n` and values `x`, some permutation fixing every
position outside the range of `js` makes `|x (π (js k))|` nonincreasing in `k`. Proof by maximising a weighted sum.
-/

namespace Gen5.Sort

def pot {n m : ℕ} (js : Fin m → Fin n) (x : Fin n → ℤ) (π : Equiv.Perm (Fin n)) : ℤ :=
  ∑ k : Fin m, ((m - k : ℕ) : ℤ) * |x (π (js k))|

theorem exists_sorting_perm {n m : ℕ} (js : Fin m → Fin n) (hinj : Function.Injective js) (x : Fin n → ℤ) :
    ∃ π : Equiv.Perm (Fin n), (∀ i, i ∉ Set.range js → π i = i) ∧
      ∀ k k' : Fin m, (k' : ℕ) = k + 1 → |x (π (js k'))| ≤ |x (π (js k))| := by
  classical
  set S := (Finset.univ : Finset (Equiv.Perm (Fin n))).filter (fun π => ∀ i, i ∉ Set.range js → π i = i)
  have hne : S.Nonempty := ⟨1, by simp [S]⟩
  obtain ⟨π, hπS, hmax⟩ := S.exists_max_image (pot js x) hne
  simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hπS
  refine ⟨π, hπS, fun k k' hk' => ?_⟩
  by_contra hlt
  push_neg at hlt
  set a := js k
  set b := js k'
  have hkk : k ≠ k' := fun h => by rw [h] at hk'; omega
  have hab : a ≠ b := fun h => hkk (hinj h)
  set π' := π * Equiv.swap a b
  have hπ'S : π' ∈ S := by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    intro i hi
    have hia : i ≠ a := fun h => hi ⟨k, h.symm⟩
    have hib : i ≠ b := fun h => hi ⟨k', h.symm⟩
    simp [π', Equiv.swap_apply_of_ne_of_ne hia hib, hπS i hi]
  have hle := hmax π' hπ'S
  have hterm : ∀ j : Fin m, j ≠ k → j ≠ k' → |x (π' (js j))| = |x (π (js j))| := by
    intro j hjk hjk'
    have hja : js j ≠ a := fun h => hjk (hinj h)
    have hjb : js j ≠ b := fun h => hjk' (hinj h)
    simp [π', Equiv.swap_apply_of_ne_of_ne hja hjb]
  have hka : |x (π' a)| = |x (π b)| := by simp [π']
  have hkb : |x (π' b)| = |x (π a)| := by simp [π']
  have hsplit : ∀ σ : Equiv.Perm (Fin n), pot js x σ =
      (∑ j ∈ (Finset.univ.erase k).erase k', ((m - j : ℕ) : ℤ) * |x (σ (js j))|) +
      ((m - k : ℕ) : ℤ) * |x (σ a)| + ((m - k' : ℕ) : ℤ) * |x (σ b)| := by
    intro σ
    unfold pot
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k),
      ← Finset.add_sum_erase _ _ (by simp [Ne.symm hkk] : k' ∈ Finset.univ.erase k)]
    ring
  have hrest : (∑ j ∈ (Finset.univ.erase k).erase k', ((m - j : ℕ) : ℤ) * |x (π' (js j))|) =
      ∑ j ∈ (Finset.univ.erase k).erase k', ((m - j : ℕ) : ℤ) * |x (π (js j))| := by
    refine Finset.sum_congr rfl fun j hj => ?_
    simp only [Finset.mem_erase] at hj
    rw [hterm j hj.2.1 hj.1]
  rw [hsplit π', hsplit π, hrest, hka, hkb] at hle
  have e : ((m - k : ℕ) : ℤ) = ((m - k' : ℕ) : ℤ) + 1 := by
    have h1 := k'.2
    have : m - (k : ℕ) = m - (k' : ℕ) + 1 := by omega
    rw [this]; push_cast; ring
  rw [e] at hle
  linarith

end Gen5.Sort
