/-
# Six-speed Stage I: the set form of the `U_C` family (2026-12-10)

A positive six-tuple `v` that is, up to order, the tuple of absolute values of `wv A B` has the same
`ML` as `wv A B` (permutation and sign invariance of `ML`), so `stageI_C` applies to it.  This is the
shape `FamC` of Theorem 1.10 (c) of YGB arXiv 2610.40694v3.  Nothing about distinctness is used.
-/
import LRSpectrumFull.Sext6.Stage1.Final

namespace LRSpectrumFull
namespace Sext6
namespace Stage1

theorem gap_perm6 (v : Fin 6 → ℤ) (σ : Equiv.Perm (Fin 6)) (t : ℝ) :
    gap (v ∘ σ) t = gap v t := by
  unfold gap
  simp only [Function.comp]
  apply le_antisymm
  · rw [Finset.le_inf'_iff]
    intro i _
    have h := Finset.inf'_le (fun m => nearestIntDist ((v (σ m) : ℝ) * t))
      (Finset.mem_univ (σ.symm i))
    rwa [Equiv.apply_symm_apply] at h
  · rw [Finset.le_inf'_iff]
    intro i _
    exact Finset.inf'_le (fun m => nearestIntDist ((v m : ℝ) * t)) (Finset.mem_univ (σ i))

theorem ML_perm6 (v : Fin 6 → ℤ) (σ : Equiv.Perm (Fin 6)) : ML (v ∘ σ) = ML v := by
  have h : gap (v ∘ σ) = gap v := funext (gap_perm6 v σ)
  unfold ML
  rw [h]

theorem ML_abs6 (w : Fin 6 → ℤ) : ML (fun i => |w i|) = ML w := by
  have hg : gap (fun i => |w i|) = gap w := by
    funext t
    unfold gap
    congr 1
    funext i
    show nearestIntDist (((|w i| : ℤ) : ℝ) * t) = nearestIntDist (((w i : ℤ) : ℝ) * t)
    rcases abs_cases (w i) with ⟨h, _⟩ | ⟨h, _⟩
    · rw [h]
    · rw [h]
      push_cast
      rw [neg_mul, nearestIntDist_neg]
  unfold ML
  rw [hg]

/-- `v` is, up to the order of its entries, the tuple of absolute values of `wv A B`. -/
def FamC (v : Fin 6 → ℤ) : Prop :=
  ∃ A B : ℤ, IsCoprime A B ∧ (∀ i, wv A B i ≠ 0) ∧
    ∃ σ : Equiv.Perm (Fin 6), ∀ j, v (σ j) = |wv A B j|

theorem ML_famC (v : Fin 6 → ℤ) (A B : ℤ) (σ : Equiv.Perm (Fin 6))
    (h : ∀ j, v (σ j) = |wv A B j|) : ML v = ML (wv A B) := by
  have e : v ∘ σ = fun i => |wv A B i| := funext h
  rw [← ML_perm6 v σ, e, ML_abs6]

/-- Set form of Theorem 14.8: for `v` in `FamC` with `A, B` as above, `ML v < 1/6` iff `Adm A B`, and
then `ML v = (P-1)/(6P)`, `P = Pval A B ≥ 11`, `P ≡ ±1 (mod 6)`. -/
theorem stageI_C_set (v : Fin 6 → ℤ) (A B : ℤ) (hc : IsCoprime A B) (hnz : ∀ i, wv A B i ≠ 0)
    (σ : Equiv.Perm (Fin 6)) (h : ∀ j, v (σ j) = |wv A B j|) :
    (ML v < 1 / 6 ↔ Adm A B) ∧
      (Adm A B → 11 ≤ Pval A B ∧ (Pval A B % 6 = 1 ∨ Pval A B % 6 = 5) ∧
        ML v = ((Pval A B : ℝ) - 1) / (6 * (Pval A B : ℝ))) := by
  rw [ML_famC v A B σ h]
  obtain ⟨h1, h2⟩ := stageI_C A B hc hnz
  exact ⟨h1, fun ha => h2 ha⟩

end Stage1
end Sext6
end LRSpectrumFull
