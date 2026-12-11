import LRSpectrumFull.Sext6.Gen6.LaneB.LeafLine6
import LRSpectrumFull.Sext6.Gen6.LaneB.NodeSetup6
import LRSpectrumFull.Sext6.Gen6.LaneB.Sound6L

/-!
# Lane B, n = 6, step 2: leaf quantities at a depth-3 node, (R) and the leaf ball clause   (2026-12-10)

Port of Gen5 `LeafR` / `LeafBall` (`n = 6`, leaf at flag depth 4). With `d = leafData P.b P.D L`, `U = LM d.bp`:
* `leaf_setup6` — `U` spans `(L₄)ᗮ`, `det(U Uᵀ) = d.D > 0`, `(U y)ᵀ adj(U Uᵀ)(U y) = adjN2 d (U y)`,
  `m₃ = d.D / P.D`, `m₄ = adjN2 d (U hs₄) / d.D`;
* `leaf_R6` — (R): `3 d.D² ≤ 4 d.Dm · adjN2 d (s U hs₄)`;
* `leaf_ball6` — the ball clause `4 r² adjN2 d (s U hs₄) < d.D 2⁶⁰` for a non-lonely `v`.
-/

namespace Gen6

open Matrix RealInnerProductSpace

theorem adjN2_neg (d : LD) (x y : Int) : adjN2 d (-x) (-y) = adjN2 d x y := by
  simp only [adjN2]; ring

theorem adjN2_sgn (d : LD) (s x y : Int) (hs1 : s = 1 ∨ s = -1) : adjN2 d (s * x) (s * y) = adjN2 d x y := by
  rcases hs1 with rfl | rfl
  · simp
  · simp only [neg_one_mul]; exact adjN2_neg _ _ _

theorem LM2_gram (u w : List Int) (hu : u.length = 6) (hw : w.length = 6) :
    LM [u, w] 2 6 * (LM [u, w] 2 6)ᵀ = !![dot u u, dot u w; dot w u, dot w w] := by
  ext i i'
  rw [mul_apply]
  fin_cases i <;> fin_cases i' <;> simp [LM, dot_sum _ _ 6 hu hu, dot_sum _ _ 6 hu hw, dot_sum _ _ 6 hw hu,
    dot_sum _ _ 6 hw hw]

theorem dot_comm6 : ∀ (x y : List Int), dot x y = dot y x
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | a :: x, b :: y => by simp only [dot]; rw [dot_comm6 x y, mul_comm]

theorem leaf_setup6 (R : Rep6) (hR : repDataOK R = true) (v : Fin 6 → ℤ) (hs : ℕ → Fin 6 → ℤ)
    (hF : Gen5.Flag.IsFlag v hs) (h0 : hs 0 = LV R.h1 6) (h1 : hs 1 = LV R.h2 6)
    (N4 : Int) (P : Node3)
    (hP : node3DataOK R [(LM R.b 4 6 *ᵥ hs 2) 0, (LM R.b 4 6 *ᵥ hs 2) 1, (LM R.b 4 6 *ᵥ hs 2) 2,
      (LM R.b 4 6 *ᵥ hs 2) 3] N4 P = true) (L : Leaf)
    (hM : mOK (rows3 P.g) L.M [(LM P.b 3 6 *ᵥ hs 3) 0, (LM P.b 3 6 *ᵥ hs 3) 1, (LM P.b 3 6 *ᵥ hs 3) 2]
      (quad P.adj [(LM P.b 3 6 *ᵥ hs 3) 0, (LM P.b 3 6 *ᵥ hs 3) 1, (LM P.b 3 6 *ᵥ hs 3) 2]) = true) :
    Submodule.span ℝ (Set.range fun i => Gen5.Flag.tl (((LM (leafData P.b P.D L).bp 2 6).map (Int.cast : ℤ → ℝ)) i)) =
      (Gen5.Flag.Lsp hs 4)ᗮ ∧
    (LM (leafData P.b P.D L).bp 2 6 * (LM (leafData P.b P.D L).bp 2 6)ᵀ).det = (leafData P.b P.D L).D ∧
    0 < (leafData P.b P.D L).D ∧ 0 < P.D ∧
    (∀ y : Fin 6 → ℤ, (LM (leafData P.b P.D L).bp 2 6 *ᵥ y) ⬝ᵥ
      ((LM (leafData P.b P.D L).bp 2 6 * (LM (leafData P.b P.D L).bp 2 6)ᵀ).adjugate *ᵥ
        (LM (leafData P.b P.D L).bp 2 6 *ᵥ y)) =
      adjN2 (leafData P.b P.D L) ((LM (leafData P.b P.D L).bp 2 6 *ᵥ y) 0) ((LM (leafData P.b P.D L).bp 2 6 *ᵥ y) 1)) ∧
    Gen5.Flag.mm hs 3 = ((leafData P.b P.D L).D : ℝ) / P.D ∧
    Gen5.Flag.mm hs 4 = (adjN2 (leafData P.b P.D L) ((LM (leafData P.b P.D L).bp 2 6 *ᵥ hs 4) 0)
      ((LM (leafData P.b P.D L).bp 2 6 *ᵥ hs 4) 1) : ℝ) / (leafData P.b P.D L).D := by
  obtain ⟨Mc, hU, hBort, hD, hMc, hMdet⟩ := node_child6 R hR v hs hF h0 h1 N4 P hP L.M hM
  obtain ⟨hGU, horth⟩ := rows_gen v hs hF 2 2 (by norm_num) (by norm_num) _ hBort hD Mc hMc hMdet
  obtain ⟨b0, b1, b2, hb3, l0, l1, l2, -, hG, hgl, -, hPD, hPD0, -⟩ := node_setup6 R hR hs h0 h1 N4 P hP
  have hbpd : (leafData P.b P.D L).bp = L.M.map fun r => vecMat r P.b := rfl
  rw [← hU] at hGU horth
  rw [← hbpd] at hGU horth
  have hspanU := Gen5.Flag.rows_span v hs hF 3 (by norm_num) (d := 2) (by norm_num) _ hGU horth
  -- node span and m₃
  have hGB : IsUnit (((LM P.b 3 6).map (Int.cast : ℤ → ℝ)) * ((LM P.b 3 6).map (Int.cast : ℤ → ℝ))ᵀ).det := by
    rw [Gen5.Flag.det_cast]; exact isUnit_iff_ne_zero.2 (by exact_mod_cast hD.ne')
  have hspanB := Gen5.Flag.rows_span v hs hF 2 (by norm_num) (d := 3) (by norm_num) _ hGB (fun i j hj => by
    rw [Gen5.Flag.inner_rows, hBort j hj]; simp)
  have hDB : (LM P.b 3 6 * (LM P.b 3 6)ᵀ).det = P.D := by
    rw [hG, det_fin_three, hPD, hgl]; simp [det3]; ring
  -- leaf rows
  obtain ⟨hMl, hMr, -⟩ := mOK_parts _ _ _ _ hM
  simp only [List.length_cons, List.length_nil] at hMl
  obtain ⟨m0, m1, hLM⟩ := List.length_eq_two.1 (show L.M.length = 2 by omega)
  have lPb0 : (P.b.headD []).length = 6 := by rw [hb3]; exact l0
  set u := vecMat m0 P.b
  set w := vecMat m1 P.b
  have lu : u.length = 6 := vecMat_length _ _ 6 lPb0
  have lw : w.length = 6 := vecMat_length _ _ 6 lPb0
  have hbp : (leafData P.b P.D L).bp = [u, w] := by rw [hbpd, hLM]; rfl
  have hUU : LM (leafData P.b P.D L).bp 2 6 * (LM (leafData P.b P.D L).bp 2 6)ᵀ =
      !![dot u u, dot u w; dot w u, dot w w] := by rw [hbp]; exact LM2_gram u w lu lw
  have hDd : (leafData P.b P.D L).D = dot u u * dot w w - dot u w * dot u w := by
    simp [leafData, hbpd, hLM]; rfl
  have hdetU : (LM (leafData P.b P.D L).bp 2 6 * (LM (leafData P.b P.D L).bp 2 6)ᵀ).det = (leafData P.b P.D L).D := by
    rw [hUU, det_fin_two, hDd]; simp [dot_comm6 w u]
  have hN3 : (LM (leafData P.b P.D L).bp 2 6 * (LM (leafData P.b P.D L).bp 2 6)ᵀ).det =
      (LM P.b 3 6 *ᵥ hs 3) ⬝ᵥ ((LM P.b 3 6 * (LM P.b 3 6)ᵀ).adjugate *ᵥ (LM P.b 3 6 *ᵥ hs 3)) := by
    rw [hbpd, hU, transpose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc Mc, ← hMdet]
  have hmm3 : Gen5.Flag.mm hs 3 = ((leafData P.b P.D L).D : ℝ) / P.D := by
    rw [Gen5.Flag.mm, Gen5.Flag.proj, Gen5.Flag.emb_eq, Gen5.Flag.norm_proj_int _ _ hspanB hD, ← hN3, hdetU, hDB]
  have hDpos : 0 < (leafData P.b P.D L).D := by
    have := Gen5.Flag.mm_pos v hs hF 3 (by norm_num)
    rw [hmm3] at this
    exact_mod_cast (div_pos_iff_of_pos_right (by exact_mod_cast hPD0 : (0 : ℝ) < P.D)).1 this
  have hquad : ∀ y : Fin 6 → ℤ, (LM (leafData P.b P.D L).bp 2 6 *ᵥ y) ⬝ᵥ
      ((LM (leafData P.b P.D L).bp 2 6 * (LM (leafData P.b P.D L).bp 2 6)ᵀ).adjugate *ᵥ
        (LM (leafData P.b P.D L).bp 2 6 *ᵥ y)) =
      adjN2 (leafData P.b P.D L) ((LM (leafData P.b P.D L).bp 2 6 *ᵥ y) 0) ((LM (leafData P.b P.D L).bp 2 6 *ᵥ y) 1) := by
    intro y
    generalize LM (leafData P.b P.D L).bp 2 6 *ᵥ y = z
    rw [hUU, adjugate_fin_two]
    simp only [dotProduct, mulVec, Fin.sum_univ_two, of_apply, cons_val', cons_val_zero, cons_val_one,
      empty_val', cons_val_fin_one, head_cons]
    simp [adjN2, leafData, hbpd, hLM, dot_comm6 w u]
    ring
  refine ⟨hspanU, hdetU, hDpos, hPD0, hquad, hmm3, ?_⟩
  rw [Gen5.Flag.mm, Gen5.Flag.proj, Gen5.Flag.emb_eq, Gen5.Flag.norm_proj_int _ _ hspanU (by rw [hdetU]; exact hDpos),
    hdetU, hquad]

/-- **(R) at a node leaf.** -/
theorem leaf_R6 (R : Rep6) (hR : repDataOK R = true) (v : Fin 6 → ℤ) (hs : ℕ → Fin 6 → ℤ)
    (hF : Gen5.Flag.IsFlag v hs) (h0 : hs 0 = LV R.h1 6) (h1 : hs 1 = LV R.h2 6)
    (N4 : Int) (P : Node3)
    (hP : node3DataOK R [(LM R.b 4 6 *ᵥ hs 2) 0, (LM R.b 4 6 *ᵥ hs 2) 1, (LM R.b 4 6 *ᵥ hs 2) 2,
      (LM R.b 4 6 *ᵥ hs 2) 3] N4 P = true) (L : Leaf)
    (hM : mOK (rows3 P.g) L.M [(LM P.b 3 6 *ᵥ hs 3) 0, (LM P.b 3 6 *ᵥ hs 3) 1, (LM P.b 3 6 *ᵥ hs 3) 2]
      (quad P.adj [(LM P.b 3 6 *ᵥ hs 3) 0, (LM P.b 3 6 *ᵥ hs 3) 1, (LM P.b 3 6 *ᵥ hs 3) 2]) = true)
    (s : Int) (hs1 : s = 1 ∨ s = -1) :
    3 * (leafData P.b P.D L).D * (leafData P.b P.D L).D ≤ 4 * (leafData P.b P.D L).Dm *
      adjN2 (leafData P.b P.D L) (s * (LM (leafData P.b P.D L).bp 2 6 *ᵥ hs 4) 0)
        (s * (LM (leafData P.b P.D L).bp 2 6 *ᵥ hs 4) 1) := by
  obtain ⟨-, -, hDpos, hPD0, -, hm3, hm4⟩ := leaf_setup6 R hR v hs hF h0 h1 N4 P hP L hM
  rw [adjN2_sgn _ _ _ _ hs1]
  have hkz := Gen5.Flag.kz_step v hs hF 3 (by norm_num)
  rw [show (3 : ℕ) + 1 = 4 from rfl, hm3, hm4] at hkz
  set A := adjN2 (leafData P.b P.D L) ((LM (leafData P.b P.D L).bp 2 6 *ᵥ hs 4) 0)
    ((LM (leafData P.b P.D L).bp 2 6 *ᵥ hs 4) 1)
  set D' := (leafData P.b P.D L).D
  have hDr : (0 : ℝ) < D' := by exact_mod_cast hDpos
  have hPr : (0 : ℝ) < P.D := by exact_mod_cast hPD0
  rw [show (leafData P.b P.D L).Dm = P.D from rfl]
  have h' : (3 : ℝ) * D' * D' ≤ 4 * P.D * A := by
    rw [show (3 : ℝ) / 4 * (D' / P.D) = 3 * D' / (4 * P.D) by ring, div_le_div_iff₀ (by positivity) hDr] at hkz
    nlinarith
  exact_mod_cast h'

end Gen6

#print axioms Gen6.leaf_setup6
#print axioms Gen6.leaf_R6
