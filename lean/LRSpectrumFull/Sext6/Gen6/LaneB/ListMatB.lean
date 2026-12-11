import LRSpectrumFull.Sext6.Gen6.Check6
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Algebra.BigOperators.Fin

/-! # Lane B: list ↔ matrix glue for `Check6` (generic dimensions)   (2026-12-10) -/

namespace Gen6

open Matrix

def LM (l : List (List Int)) (r c : ℕ) : Matrix (Fin r) (Fin c) ℤ := fun i j => (l.getD i []).getD j 0
def LV (l : List Int) (m : ℕ) : Fin m → ℤ := fun i => l.getD i 0

theorem dot_sum : ∀ (x y : List Int) (m : ℕ), x.length = m → y.length = m →
    dot x y = ∑ j : Fin m, x.getD j 0 * y.getD j 0
  | [], [], 0, _, _ => by simp [dot]
  | a :: x, b :: y, m + 1, hx, hy => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hx hy
    rw [Fin.sum_univ_succ, dot, dot_sum x y m hx hy]; simp
  | [], _ :: _, _, hx, hy => by simp at hx hy; omega
  | _ :: _, [], _, hx, hy => by simp at hx hy; omega
  | [], [], _ + 1, hx, _ => by simp at hx
  | _ :: _, _ :: _, 0, hx, _ => by simp at hx

theorem col_length (a : List (List Int)) (j : ℕ) : (col a j).length = a.length := by simp [col]

theorem col_getD (a : List (List Int)) (j l : ℕ) : (col a j).getD l 0 = (a.getD l []).getD j 0 := by
  simp only [col, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases h : a[l]? <;> simp

theorem vecMat_getD (r : List Int) (a : List (List Int)) (m c : ℕ) (hm : 0 < m) (hr : r.length = m)
    (ha : a.length = m) (hac : ∀ row ∈ a, row.length = c) (j : Fin c) :
    (vecMat r a).getD j 0 = ∑ l : Fin m, r.getD l 0 * (a.getD l []).getD j 0 := by
  have hh : (a.headD []).length = c := by
    cases a with
    | nil => simp at ha; omega
    | cons x xs => exact hac x (by simp)
  unfold vecMat; rw [hh]
  have e : ((List.range c).map fun j => dot r (col a j)).getD j 0 = dot r (col a j) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range j.2]; rfl
  rw [e, dot_sum r (col a j) m hr (by rw [col_length, ha])]
  simp only [col_getD]

theorem vecMat_length (r : List Int) (a : List (List Int)) (c : ℕ) (hac : (a.headD []).length = c) :
    (vecMat r a).length = c := by unfold vecMat; rw [hac]; simp

/-- `LM (M.map (· a)) = LM M * LM a` -/
theorem LM_map_vecMat (M a : List (List Int)) (r m c : ℕ) (hm : 0 < m) (hM : ∀ row ∈ M, row.length = m)
    (ha : a.length = m) (hac : ∀ row ∈ a, row.length = c) :
    LM (M.map fun x => vecMat x a) r c = LM M r m * LM a m c := by
  ext i j
  simp only [LM, mul_apply]
  by_cases hi : (i : ℕ) < M.length
  · have : (M.map fun x => vecMat x a).getD i [] = vecMat (M.getD i []) a := by
      simp [List.getD_eq_getElem?_getD, hi]
    rw [this, vecMat_getD _ a m c hm (hM _ (by simp [List.getD_eq_getElem?_getD, hi])) ha hac]
  · have h1 : (M.map fun x => vecMat x a).getD i [] = [] := by
      simp [List.getD_eq_getElem?_getD, not_lt.1 hi]
    have h2 : M.getD i [] = [] := by simp [List.getD_eq_getElem?_getD, not_lt.1 hi]
    rw [h1, h2]; simp

/-- a row list with `dot r c = 0` for each row -/
theorem LM_mulVec_zero (M : List (List Int)) (c : List Int) (r m : ℕ) (hMl : M.length = r)
    (hM : ∀ row ∈ M, row.length = m ∧ dot row c = 0) (hc : c.length = m) : LM M r m *ᵥ LV c m = 0 := by
  funext i
  have hi : (i : ℕ) < M.length := by rw [hMl]; exact i.2
  have hmem : M.getD i [] ∈ M := by simp [List.getD_eq_getElem?_getD, hi]
  obtain ⟨hl, hd⟩ := hM _ hmem
  rw [dot_sum _ _ m hl hc] at hd
  simpa [mulVec, dotProduct, LM, LV] using hd

end Gen6

#print axioms Gen6.LM_map_vecMat
