import LRSpectrumFull.Sext6.Gen6.LaneB.FoundExc6
import LRSpectrumFull.Sext6.Gen5.LeafPoly

/-!
# Lane B, n = 6, step 2: node-leaf link to `Exc6`   (2026-12-10)

`leaf_exc6`: a normalised box point `(c1, c2)` of an accepted node leaf passing `keepI2`, through which a non-lonely
admissible `v = λ · lineVec` passes, is a listed line (`leafOK_sound6`); its result is `F` (`W` would make `v` lonely,
`Z` non-admissible), so `found_exc6` gives `Exc6 v`. No extra `linesOK` pass is needed at n = 6: `resOK .F` already
pins the sorted absolute values to `found12`.
-/

namespace Gen6

open Gen6L LRSpectrumFull

def Adm6 (v : Fin 6 → ℤ) : Prop := (∀ i, v i ≠ 0) ∧ ∀ i j, i ≠ j → (v i).natAbs ≠ (v j).natAbs

theorem lineVec_length6 (bp : List (List Int)) (c1 c2 : Int) : (lineVec bp c1 c2).length = 6 := by
  simp [lineVec]

theorem witness_ok6 (v a q : Int) (hq : 0 < q) (h : q ≤ 6 * dist (v * a) q) :
    (1 : ℝ) / 6 ≤ nearestIntDist ((v : ℝ) * ((a : ℝ) / q)) := by
  have e : (v : ℝ) * ((a : ℝ) / q) = ((v * a : Int) : ℝ) / q := by push_cast; ring
  have hd := Gen5.witness_dist (v * a) q hq
  rw [nearestIntDist, e, hd]
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  rw [le_div_iff₀ hqr]
  have : (q : ℝ) ≤ 6 * (dist (v * a) q : ℝ) := by exact_mod_cast h
  have e2 : (Gen5.dist (v * a) q : ℝ) = (dist (v * a) q : ℝ) := rfl
  linarith

theorem lonely_of_W6 (w : List Int) (hw : w.length = 6) (a q : Int)
    (h : resOK w (.W a q) = true) : Lonely6 (vecL6 w) := by
  simp only [resOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  refine ⟨(a : ℝ) / q, fun i => ?_⟩
  have hi : (i : Nat) < w.length := by rw [hw]; exact i.2
  have hm : w.getD i 0 ∈ w := by
    have e : w.getD i 0 = w[i] := by simp [List.getD, hi]
    rw [e]; exact List.getElem_mem hi
  exact witness_ok6 _ a q h.1 (h.2 _ hm)

theorem not_adm_of_Z6 (w : List Int) (hw : w.length = 6) (h : resOK w .Z = true) : ¬ Adm6 (vecL6 w) := by
  intro ⟨h0, hd⟩
  simp only [resOK, Bool.or_eq_true, List.any_eq_true, beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq,
    List.mem_range] at h
  rcases h with ⟨x, hx, hx0⟩ | ⟨j, hj, l, hl, hjl, he⟩
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    have hi6 : i < 6 := hw ▸ hi
    apply h0 ⟨i, hi6⟩
    have e : w.getD i 0 = w[i] := by simp [List.getD, hi]
    simp only [vecL6]; rw [e]; exact hx0
  · apply hd ⟨j, hj⟩ ⟨l, hl⟩ (by intro e; simp at e; omega)
    simpa [vecL6] using he

theorem lonely_of_mul6 (v w : Fin 6 → ℤ) (lam : ℝ) (hl : lam ≠ 0) (h : ∀ j, (v j : ℝ) = lam * w j)
    (hw : Lonely6 w) : Lonely6 v := by
  obtain ⟨t, ht⟩ := hw
  refine ⟨t / lam, fun i => ?_⟩
  have e : (v i : ℝ) * (t / lam) = (w i : ℝ) * t := by rw [h i]; field_simp
  rw [e]; exact ht i

theorem adm_of_mul6 (v w : Fin 6 → ℤ) (lam : ℝ) (h : ∀ j, (v j : ℝ) = lam * w j) (hv : Adm6 v) : Adm6 w := by
  refine ⟨fun i h0 => hv.1 i (by have := h i; rw [h0] at this; simp at this; exact_mod_cast this),
    fun i j hij he => hv.2 i j hij ?_⟩
  have ha : |(w i : ℝ)| = |(w j : ℝ)| := by
    rw [Int.cast_abs.symm, Int.cast_abs.symm, Int.abs_eq_natAbs, Int.abs_eq_natAbs, he]
  have hb : |(v i : ℝ)| = |(v j : ℝ)| := by rw [h i, h j, abs_mul, abs_mul, ha]
  have : |v i| = |v j| := by exact_mod_cast hb
  rw [Int.abs_eq_natAbs, Int.abs_eq_natAbs] at this
  exact_mod_cast this

theorem leaf_exc6 (P : Node3) (hD : 0 < P.D) (c : List Int) (N : Int) (L : Leaf) (hL : leafOK P c N L = true)
    (v : Fin 6 → ℤ) (hadm : Adm6 v) (hnl : ¬ Lonely6 v)
    (c1 c2 : Int) (hn : 0 < c1 ∨ (c1 = 0 ∧ 0 < c2)) (h1 : c1.natAbs ≤ L.e1) (h2 : c2.natAbs ≤ L.e2)
    (hk : keepI2 L (leafData P.b P.D L) c1 c2) (lam : ℝ) (hlam : lam ≠ 0)
    (hv : ∀ j : Fin 6, (v j : ℝ) = lam * ((lineVec (leafData P.b P.D L).bp c1 c2).getD j 0 : ℤ)) : Exc6 v := by
  obtain ⟨hcov, hres⟩ := leafOK_sound6 P hD c N L hL
  obtain ⟨l, hl, e1, e2⟩ := hcov c1 c2 hn h1 h2 hk
  subst e1 e2
  have hr := hres l hl
  have hlen := lineVec_length6 (leafData P.b P.D L).bp l.c1 l.c2
  have hv' : ∀ j, (v j : ℝ) = lam * (vecL6 (lineVec (leafData P.b P.D L).bp l.c1 l.c2) j : ℤ) := hv
  revert hr
  cases l.res with
  | W a q =>
    intro hr
    exact absurd (lonely_of_mul6 v _ lam hlam hv' (lonely_of_W6 _ hlen a q hr)) hnl
  | Z =>
    intro hr
    exact absurd (adm_of_mul6 v _ lam hv' hadm) (not_adm_of_Z6 _ hlen hr)
  | F =>
    intro hr
    exact found_exc6 _ hlen hr v lam hlam hv

end Gen6

#print axioms Gen6.leaf_exc6
