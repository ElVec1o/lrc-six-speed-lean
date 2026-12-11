import LRSpectrumFull.Sext6.Gen6.LaneB.LeafBall6

/-!
# Lane B, n = 6, step 2: primitivity of the node-leaf line (gcd clause of `keepI2`)   (2026-12-10)
Port of Gen5 `leaf_gcd`.
-/

namespace Gen6

open Matrix RealInnerProductSpace

theorem dot_prefix6 : ∀ (x y : List Int) {m : ℕ}, y.length = m →
    dot x y = ∑ k : Fin m, x.getD k 0 * y.getD k 0
  | [], y, m, _ => by cases y <;> simp [dot]
  | a :: x, [], m, hy => by subst hy; simp [dot]
  | a :: x, b :: y, m, hy => by
    subst hy
    erw [Fin.sum_univ_succ]
    simp only [dot, List.getD_cons_zero, Fin.val_succ, List.getD_cons_succ]
    rw [dot_prefix6 x y rfl]
    rfl

theorem leaf_gcd6 (R : Rep6) (hR : repDataOK R = true) (v : Fin 6 → ℤ) (hs : ℕ → Fin 6 → ℤ)
    (hF : Gen5.Flag.IsFlag v hs) (h0 : hs 0 = LV R.h1 6) (h1 : hs 1 = LV R.h2 6)
    (N4 : Int) (P : Node3)
    (hP : node3DataOK R [(LM R.b 4 6 *ᵥ hs 2) 0, (LM R.b 4 6 *ᵥ hs 2) 1, (LM R.b 4 6 *ᵥ hs 2) 2,
      (LM R.b 4 6 *ᵥ hs 2) 3] N4 P = true) (L : Leaf)
    (hM : mOK (rows3 P.g) L.M [(LM P.b 3 6 *ᵥ hs 3) 0, (LM P.b 3 6 *ᵥ hs 3) 1, (LM P.b 3 6 *ᵥ hs 3) 2]
      (quad P.adj [(LM P.b 3 6 *ᵥ hs 3) 0, (LM P.b 3 6 *ᵥ hs 3) 1, (LM P.b 3 6 *ᵥ hs 3) 2]) = true)
    (hX : rightInvOK (leafData P.b P.D L).bp L.X 2 = true) (s : Int) (hs1 : s = 1 ∨ s = -1) :
    Nat.gcd (s * (LM (leafData P.b P.D L).bp 2 6 *ᵥ hs 4) 0).natAbs
      (s * (LM (leafData P.b P.D L).bp 2 6 *ᵥ hs 4) 1).natAbs = 1 := by
  obtain ⟨hspan, -, -, -, -, -, -⟩ := leaf_setup6 R hR v hs hF h0 h1 N4 P hP L hM
  set U := LM (leafData P.b P.D L).bp 2 6
  have hsabs : ∀ z : Int, (s * z).natAbs = z.natAbs := by
    intro z; rcases hs1 with rfl | rfl <;> simp
  rw [hsabs, hsabs]
  set Xm : Matrix (Fin 6) (Fin 2) ℤ := fun k j => (L.X.getD k []).getD j 0
  have hUX : U * Xm = 1 := by
    simp only [rightInvOK, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at hX
    obtain ⟨⟨hl, -⟩, hij⟩ := hX
    ext i j
    have h := hij i i.2 j j.2
    rw [mul_apply, one_apply]
    have e : ∑ k : Fin 6, U i k * Xm k j = dot ((leafData P.b P.D L).bp.getD i [])
        (L.X.map fun row => row.getD (j : Nat) 0) := by
      rw [dot_prefix6 _ _ (m := 6) (by simp [hl])]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hk : (k : Nat) < L.X.length := by rw [hl]; exact k.2
      simp [U, LM, Xm, List.getD, hk]
    rw [e, h]
    by_cases hij' : i = j
    · subst hij'; simp
    · have : (i : Nat) ≠ j := fun h => hij' (Fin.ext h)
      simp [hij', this]
  have hker := Gen5.Flag.ker_of_span hs 3 U hspan
  set c := U *ᵥ hs 4
  set g : Int := (Nat.gcd (c 0).natAbs (c 1).natAbs : Int)
  have hdiv := Gen5.Flag.prim_child v hs hF 3 (by norm_num) U Xm hUX hker g ![c 0 / g, c 1 / g] (by
    ext i
    fin_cases i
    · simp [g]
      exact (Int.mul_ediv_cancel' (by exact_mod_cast Int.gcd_dvd_left (c 0) (c 1))).symm
    · simp [g]
      exact (Int.mul_ediv_cancel' (by exact_mod_cast Int.gcd_dvd_right (c 0) (c 1))).symm)
  have : (g : Int) = 1 ∨ g = -1 := Int.isUnit_iff.1 (isUnit_of_dvd_one hdiv)
  rcases this with h | h
  · simp only [g] at h; exact_mod_cast h
  · exfalso; have : (0 : Int) ≤ g := by positivity
    omega

end Gen6

#print axioms Gen6.leaf_gcd6
