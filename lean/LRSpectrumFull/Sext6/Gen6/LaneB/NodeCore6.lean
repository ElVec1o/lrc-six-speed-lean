import LRSpectrumFull.Sext6.Gen6.LaneB.LeafSetup6

/-!
# Lane B, n = 6: node-level core facts at the depth-3 node   (2026-12-10)

With `Bz = LM P.b 3 6`: rows span `(L₃)ᗮ`, `det(Bz Bzᵀ) = P.D`, `z·adj(Bz Bzᵀ) z = quad P.adj z`,
`m₃ = quad P.adj c / P.D`, and the coordinate weights `‖π e_j‖² = P.wn_j / P.D`.
-/

namespace Gen6

open Matrix RealInnerProductSpace

theorem node_core6 (R : Rep6) (hR : repDataOK R = true) (v : Fin 6 → ℤ) (hs : ℕ → Fin 6 → ℤ)
    (hF : Gen5.Flag.IsFlag v hs) (h0 : hs 0 = LV R.h1 6) (h1 : hs 1 = LV R.h2 6)
    (N4 : Int) (P : Node3)
    (hP : node3DataOK R [(LM R.b 4 6 *ᵥ hs 2) 0, (LM R.b 4 6 *ᵥ hs 2) 1, (LM R.b 4 6 *ᵥ hs 2) 2,
      (LM R.b 4 6 *ᵥ hs 2) 3] N4 P = true) :
    Submodule.span ℝ (Set.range fun i => Gen5.Flag.tl (((LM P.b 3 6).map (Int.cast : ℤ → ℝ)) i)) =
      (Gen5.Flag.Lsp hs 3)ᗮ ∧
    (LM P.b 3 6 * (LM P.b 3 6)ᵀ).det = P.D ∧ 0 < P.D ∧
    (∀ z : Fin 3 → ℤ, z ⬝ᵥ ((LM P.b 3 6 * (LM P.b 3 6)ᵀ).adjugate *ᵥ z) = quad P.adj [z 0, z 1, z 2]) ∧
    Gen5.Flag.mm hs 3 = (quad P.adj [(LM P.b 3 6 *ᵥ hs 3) 0, (LM P.b 3 6 *ᵥ hs 3) 1,
      (LM P.b 3 6 *ᵥ hs 3) 2] : ℝ) / P.D ∧
    (∀ j : Fin 6, ‖(Gen5.Flag.Lsp hs 3)ᗮ.starProjection (EuclideanSpace.single j (1 : ℝ))‖ ^ 2 =
      (P.wn.getD j 0 : ℝ) / P.D) := by
  obtain ⟨b0, b1, b2, hb3, l0, l1, l2, hBort, hG, hgl, hPadj, hPD, hPD0, hwn⟩ :=
    node_setup6 R hR hs h0 h1 N4 P hP
  have hD : 0 < (LM P.b 3 6 * (LM P.b 3 6)ᵀ).det := by
    rw [hG, det_fin_three]; rw [hPD, hgl] at hPD0; simp [det3] at hPD0 ⊢; linarith
  have hDB : (LM P.b 3 6 * (LM P.b 3 6)ᵀ).det = P.D := by
    rw [hG, det_fin_three, hPD, hgl]; simp [det3]; ring
  have hGB : IsUnit (((LM P.b 3 6).map (Int.cast : ℤ → ℝ)) * ((LM P.b 3 6).map (Int.cast : ℤ → ℝ))ᵀ).det := by
    rw [Gen5.Flag.det_cast]; exact isUnit_iff_ne_zero.2 (by exact_mod_cast hD.ne')
  have hspan := Gen5.Flag.rows_span v hs hF 2 (by norm_num) (d := 3) (by norm_num) _ hGB (fun i j hj => by
    rw [Gen5.Flag.inner_rows, hBort j hj]; simp)
  have hq : ∀ z : Fin 3 → ℤ, z ⬝ᵥ ((LM P.b 3 6 * (LM P.b 3 6)ᵀ).adjugate *ᵥ z) = quad P.adj [z 0, z 1, z 2] := by
    intro z
    rw [hG, adjugate_fin_three, hPadj, hgl]
    generalize dot b0 b0 = g00
    generalize dot b0 b1 = g01
    generalize dot b0 b2 = g02
    generalize dot b1 b0 = g10
    generalize dot b1 b1 = g11
    generalize dot b1 b2 = g12
    generalize dot b2 b0 = g20
    generalize dot b2 b1 = g21
    generalize dot b2 b2 = g22
    simp [quad, adj3, matVec, dot, dotProduct, mulVec, Fin.sum_univ_three, List.range_succ]
    ring
  have hmm : Gen5.Flag.mm hs 3 = (quad P.adj [(LM P.b 3 6 *ᵥ hs 3) 0, (LM P.b 3 6 *ᵥ hs 3) 1,
      (LM P.b 3 6 *ᵥ hs 3) 2] : ℝ) / P.D := by
    rw [Gen5.Flag.mm, Gen5.Flag.proj, Gen5.Flag.emb_eq, Gen5.Flag.norm_proj_int _ _ hspan hD, hq, hDB]
  refine ⟨hspan, hDB, hPD0, hq, hmm, fun j => ?_⟩
  have e : EuclideanSpace.single j (1 : ℝ) = Gen5.Flag.tl fun i => (((Pi.single j 1 : Fin 6 → ℤ) i : ℤ) : ℝ) := by
    ext i; simp [Gen5.Flag.tl, EuclideanSpace.single, Pi.single_apply]
  rw [e, Gen5.Flag.norm_proj_int _ _ hspan hD, hq, hDB, hwn]
  congr 2
  have hcolL : col P.b j = [b0.getD j 0, b1.getD j 0, b2.getD j 0] := by simp [hb3, col]
  have hj6 : (j : Nat) < 6 := j.2
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj6, Option.map_some,
    Option.getD_some, hcolL]
  simp [mulVec_single_one, LM, hb3, transpose_apply]

end Gen6

#print axioms Gen6.node_core6
