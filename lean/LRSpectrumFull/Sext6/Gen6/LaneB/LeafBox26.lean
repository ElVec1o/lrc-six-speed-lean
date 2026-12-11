import LRSpectrumFull.Sext6.Gen6.LaneB.LeafBox6

/-!
# Lane B, n = 6: assembly of the node-leaf box bound (port of Gen5 LeafBox2)   (2026-12-10)
-/

namespace Gen6

open Matrix RealInnerProductSpace

theorem leaf_box6 (R : Rep6) (hR : repDataOK R = true) (v : Fin 6 → ℤ) (hv : v ≠ 0) (hs : ℕ → Fin 6 → ℤ)
    (hF : Gen5.Flag.IsFlag v hs) (h0 : hs 0 = LV R.h1 6) (h1 : hs 1 = LV R.h2 6)
    (N4 : Int) (P : Node3)
    (hP : node3DataOK R [(LM R.b 4 6 *ᵥ hs 2) 0, (LM R.b 4 6 *ᵥ hs 2) 1, (LM R.b 4 6 *ᵥ hs 2) 2,
      (LM R.b 4 6 *ᵥ hs 2) 3] N4 P = true) (L : Leaf)
    (hM : mOK (rows3 P.g) L.M [(LM P.b 3 6 *ᵥ hs 3) 0, (LM P.b 3 6 *ᵥ hs 3) 1, (LM P.b 3 6 *ᵥ hs 3) 2]
      (quad P.adj [(LM P.b 3 6 *ᵥ hs 3) 0, (LM P.b 3 6 *ᵥ hs 3) 1, (LM P.b 3 6 *ᵥ hs 3) 2]) = true)
    (hb : ballOK (leafData P.b P.D L).bp (leafData P.b P.D L).D (leafData P.b P.D L).wn L.ball = true)
    (hpo : polyOK (leafData P.b P.D L).bp L = true)
    (hbox : leafBoxOK L (leafData P.b P.D L) = true)
    (hpp : ∀ k, k < 4 → L.pp.getD k 0 < L.poly.length)
    (hNL : ¬ ∃ t : ℝ, ∀ j, (1 : ℝ) / 6 ≤ Gen5.Flag.dZ ((v j : ℝ) * t))
    (s : Int) (hs1 : s = 1 ∨ s = -1) :
    (s * (LM (leafData P.b P.D L).bp 2 6 *ᵥ hs 4) 0).natAbs ≤ L.e1 ∧ (s * (LM (leafData P.b P.D L).bp 2 6 *ᵥ hs 4) 1).natAbs ≤ L.e2 := by
  have hball := leaf_ball6 R hR v hv hs hF h0 h1 N4 P hP L hM hb hNL s hs1
  have hkill := leaf_poly6 R hR v hv hs hF h0 h1 N4 P hP L hM hpo hNL s hs1
  obtain ⟨-, -, hDpos, -, -, -, -⟩ := leaf_setup6 R hR v hs hF h0 h1 N4 P hP L hM
  set d := leafData P.b P.D L
  set c1 := s * (LM d.bp 2 6 *ᵥ hs 4) 0
  set c2 := s * (LM d.bp 2 6 *ᵥ hs 4) 1
  have hcs := leaf_cs6 d c1 c2 (leafData_D6 P.b P.D L)
  obtain ⟨ha11, ha22⟩ := leafData_a_nonneg6 P.b P.D L
  have hpo' := hpo
  simp only [polyOK, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hpo'
  have hq : 0 < L.q := hpo'.1.1.1
  have hlen : 3 ≤ L.poly.length := hpo'.1.2
  obtain ⟨K, hK⟩ := polyKill_false L.q hq L.poly c1 c2 hkill (by intro h; rw [h] at hlen; simp at hlen)
  have hpm : ∀ k, k < 4 → L.poly.getD (L.pp.getD k 0) (0, 0) ∈ L.poly := by
    intro k hk
    have := hpp k hk
    have e : L.poly.getD (L.pp.getD k 0) (0, 0) = L.poly[L.pp.getD k 0] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem this]; rfl
    rw [e]; exact List.getElem_mem this
  have hdiff : ∀ Q ∈ L.poly, ∀ Q' ∈ L.poly, |c1 * (Q.1 - Q'.1) + c2 * (Q.2 - Q'.2)| < L.q := by
    intro Q hQ Q' hQ'
    obtain ⟨a1, a2⟩ := hK _ hQ
    obtain ⟨b1, b2⟩ := hK _ hQ'
    rw [abs_lt]; constructor <;> nlinarith
  have m0 := hpm 0 (by norm_num)
  have m1 := hpm 1 (by norm_num)
  have m2 := hpm 2 (by norm_num)
  have m3 := hpm 3 (by norm_num)
  simp only [leafBoxOK, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hbox
  generalize L.poly.getD (L.pp.getD 0 0) (0, 0) = P0 at hbox m0
  generalize L.poly.getD (L.pp.getD 1 0) (0, 0) = P1 at hbox m1
  generalize L.poly.getD (L.pp.getD 2 0) (0, 0) = P2 at hbox m2
  generalize L.poly.getD (L.pp.getD 3 0) (0, 0) = P3 at hbox m3
  have hu := hdiff P0 m0 P1 m1
  have hw := hdiff P2 m2 P3 m3
  simp only [Int.natCast_natAbs] at hbox
  obtain ⟨hb1, hb2⟩ := hbox
  have hdpos : ∀ X : Int, 0 < X.natAbs → 0 < |X| := fun X h => abs_pos.2 (Int.natAbs_pos.1 h)
  constructor
  · apply natAbs_le_of_abs_lt6
    rcases hb1 with h | ⟨hdt0, hpar⟩
    · exact box_ell6 d.D (adjN2 d c1 c2) d.a22 c1 ((L.e1 : Int) + 1) L.ball.r hDpos ha22 hcs.1 hball h (by omega)
    · refine box_par6 c1 _ _ (P0.2 - P1.2) (P2.2 - P3.2) _ L.q _ hq hu hw ?_ (hdpos _ hdt0) hpar (by omega)
      rw [← abs_mul]; congr 1; ring
  · apply natAbs_le_of_abs_lt6
    rcases hb2 with h | ⟨hdt0, hpar⟩
    · exact box_ell6 d.D (adjN2 d c1 c2) d.a11 c2 ((L.e2 : Int) + 1) L.ball.r hDpos ha11 hcs.2 hball h (by omega)
    · refine box_par6 c2 _ _ (P2.1 - P3.1) (P0.1 - P1.1) _ L.q _ hq hw hu ?_ (hdpos _ hdt0) (by linarith) (by omega)
      rw [← abs_mul]; congr 1; ring

end Gen6

#print axioms Gen6.leaf_box6
