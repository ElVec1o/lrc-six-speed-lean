import LRSpectrumFull.Sext6.Gen5.Rechoose

/-!
# Gen5: generic integer matrices from lists, a kernel-evaluable determinant, adjugate by certificate (2026-12-10)

* `toM l m k` : the `m × k` matrix of a row list (`getD` with zero default).
* `detF m A` : Laplace expansion along the first row; `detF_eq : detF m A = A.det`.
* `adjOK G A` : `G * A = det G • 1` checked entrywise; with `det G ≠ 0` this forces `A = adjugate G` (`adj_of_ok`).
-/

namespace Gen5.LM

open Matrix

def toM (l : List (List Int)) (m k : ℕ) : Matrix (Fin m) (Fin k) ℤ := fun i j => (l.getD i []).getD j 0

/-- Laplace expansion along row 0 -/
def detF : (m : ℕ) → (Fin m → Fin m → ℤ) → ℤ
  | 0, _ => 1
  | m + 1, A => ∑ j : Fin (m + 1), (-1) ^ (j : ℕ) * A 0 j * detF m (fun i k => A i.succ (j.succAbove k))

theorem detF_eq : ∀ (m : ℕ) (A : Matrix (Fin m) (Fin m) ℤ), detF m A = A.det
  | 0, A => by simp [detF]
  | m + 1, A => by
    rw [detF, det_succ_row_zero]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [detF_eq m]; rfl

/-- entrywise check of `G * A = d • 1` -/
def adjOK (m : ℕ) (G A : Fin m → Fin m → ℤ) (d : ℤ) : Bool :=
  (List.finRange m).all fun i => (List.finRange m).all fun j =>
    (∑ l : Fin m, G i l * A l j) == if i = j then d else 0

theorem adj_of_ok (m : ℕ) (G A : Matrix (Fin m) (Fin m) ℤ) (h : adjOK m G A G.det = true) (hd : G.det ≠ 0) :
    A = G.adjugate := by
  have hGA : G * A = G.det • (1 : Matrix (Fin m) (Fin m) ℤ) := by
    ext i j
    simp only [adjOK, List.all_eq_true, List.mem_finRange, true_implies, beq_iff_eq] at h
    rw [mul_apply, h i j, smul_apply, one_apply, smul_eq_mul]
    split_ifs <;> simp
  have hGadj : G * G.adjugate = G.det • (1 : Matrix (Fin m) (Fin m) ℤ) := mul_adjugate G
  -- cancel `G` over `ℚ`
  have hinj : ∀ X Y : Matrix (Fin m) (Fin m) ℤ, G * X = G * Y → X = Y := by
    intro X Y hXY
    have e : G.adjugate * (G * X) = G.adjugate * (G * Y) := by rw [hXY]
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, adjugate_mul, smul_mul, smul_mul, Matrix.one_mul,
      Matrix.one_mul] at e
    ext i j
    have := congrFun (congrFun e i) j
    simp only [smul_apply, smul_eq_mul] at this
    exact mul_left_cancel₀ hd this
  exact hinj _ _ (hGA.trans hGadj.symm)

example : detF 5 (toM [[2,1,0,0,1],[1,3,1,0,0],[0,1,4,1,0],[0,0,1,5,1],[1,0,0,1,6]] 5 5) = 442 := by decide +kernel

end Gen5.LM
