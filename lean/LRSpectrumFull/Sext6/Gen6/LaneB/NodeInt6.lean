import LRSpectrumFull.Sext6.Gen6.LaneB.NodeLF6

/-!
# Lane B (2026-12-10): the integer clauses of the depth-3 node class, from `node_lfacts6`

For `c = LM P.b 3 6 · hs 3` and `N = quad P.adj c`: ellipsoid, (R), R+, gcd, (S) for every ball, and the box.
-/

namespace Gen6

open Matrix RealInnerProductSpace

def cl3 (c : Fin 3 → ℤ) : List Int := [c 0, c 1, c 2]

/-- the ball point at the node, for a ball passing `ballOK` -/
theorem node_ball_point6 (R : Rep6) (hR : repDataOK R = true) (v : Fin 6 → ℤ) (hs : ℕ → Fin 6 → ℤ)
    (hF : Gen5.Flag.IsFlag v hs) (h0 : hs 0 = LV R.h1 6) (h1 : hs 1 = LV R.h2 6)
    (N4 : Int) (P : Node3)
    (hP : node3DataOK R [(LM R.b 4 6 *ᵥ hs 2) 0, (LM R.b 4 6 *ᵥ hs 2) 1, (LM R.b 4 6 *ᵥ hs 2) 2,
      (LM R.b 4 6 *ᵥ hs 2) 3] N4 P = true) (bl : Ball) (hb : ballOK P.b P.D P.wn bl = true) :
    ∃ x : Gen5.Flag.E 6, x ∈ (Gen5.Flag.Lsp hs 3)ᗮ ∧ 0 ≤ (bl.r : ℝ) / 2 ^ 30 ∧
      (∀ j : Fin 6, (bl.r : ℝ) / 2 ^ 30 *
        ‖(Gen5.Flag.Lsp hs 3)ᗮ.starProjection (EuclideanSpace.single j (1 : ℝ))‖ ≤ Gen5.Flag.dZ (x j) - 1 / 6) ∧
      ⟪Gen5.Flag.emb (hs 3), x⟫ = ((dot (cl3 (LM P.b 3 6 *ᵥ hs 3)) bl.t : ℤ) : ℝ) / 2 ^ 40 := by
  obtain ⟨b0, b1, b2, hb3, l0, l1, l2, -, hG, hgl, hPadj, -, -, hwn⟩ := node_setup6 R hR hs h0 h1 N4 P hP
  obtain ⟨hspan, hdet, hPD0, hq, -, -⟩ := node_core6 R hR v hs hF h0 h1 N4 P hP
  simp only [ballOK, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true, List.mem_range,
    forceI_eq] at hb
  obtain ⟨⟨⟨hr0, hlt⟩, _⟩, hj⟩ := hb
  rw [hb3] at hlt
  simp only [List.length_cons, List.length_nil] at hlt
  obtain ⟨t0, t1, t2, ht⟩ := List.length_eq_three.1 hlt
  have hcolL : ∀ j : ℕ, col P.b j = [b0.getD j 0, b1.getD j 0, b2.getD j 0] := by intro j; simp [hb3, col]
  have hLM : ∀ (i : Fin 3) (j : Fin 6), LM P.b 3 6 i j = ![b0.getD j 0, b1.getD j 0, b2.getD j 0] i := by
    intro i j; fin_cases i <;> simp [LM, hb3]
  obtain ⟨x, hx, hρ, hball, hin⟩ := Gen5.Flag.ball_point_n (LM P.b 3 6) _ hspan P.D hPD0 hdet ![t0, t1, t2] bl.r hr0
    6 (by norm_num) (fun j => by
      obtain ⟨ha, hle⟩ := hj j j.2
      have hd : ∑ i, (![t0, t1, t2] : Fin 3 → ℤ) i * LM P.b 3 6 i j = dot bl.t (col P.b j) := by
        rw [ht, hcolL]; simp [Fin.sum_univ_three, dot, hLM]; ring
      have hw : (fun i => LM P.b 3 6 i j) ⬝ᵥ ((LM P.b 3 6 * (LM P.b 3 6)ᵀ).adjugate *ᵥ fun i => LM P.b 3 6 i j) =
          P.wn.getD j 0 := by
        rw [hq, hwn]
        simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range j.2, Option.map_some,
          Option.getD_some, hcolL, hLM]
        rfl
      rw [hd, hw]
      exact ⟨ha, le_of_eq_of_le (by norm_num; left; left; rfl) hle⟩)
  refine ⟨x, hx, hρ, hball, ?_⟩
  rw [hin (hs 3), ht]
  simp [cl3, dot, dotProduct, Fin.sum_univ_three]
  ring

theorem rmax_mem6 : ∀ (bs : List Ball) (a : Int),
    bs.foldl (fun m bl => max m bl.r) a = a ∨ ∃ bl ∈ bs, bs.foldl (fun m bl => max m bl.r) a = bl.r
  | [], a => Or.inl rfl
  | b :: bs, a => by
    rcases rmax_mem6 bs (max a b.r) with h | ⟨bl, hbl, h⟩
    · simp only [List.foldl_cons, h]
      rcases max_choice a b.r with h' | h'
      · exact Or.inl h'
      · exact Or.inr ⟨b, List.mem_cons_self .., h'⟩
    · exact Or.inr ⟨bl, List.mem_cons_of_mem _ hbl, by simpa using h⟩

theorem node_int6 (R : Rep6) (hR : repDataOK R = true) (v : Fin 6 → ℤ) (hv : v ≠ 0) (hs : ℕ → Fin 6 → ℤ)
    (hF : Gen5.Flag.IsFlag v hs) (h0 : hs 0 = LV R.h1 6) (h1 : hs 1 = LV R.h2 6)
    (N4 : Int) (P : Node3)
    (hP : node3DataOK R [(LM R.b 4 6 *ᵥ hs 2) 0, (LM R.b 4 6 *ᵥ hs 2) 1, (LM R.b 4 6 *ᵥ hs 2) 2,
      (LM R.b 4 6 *ᵥ hs 2) 3] N4 P = true)
    (hNL : ¬ ∃ t : ℝ, ∀ j, (1 : ℝ) / 6 ≤ Gen5.Flag.dZ ((v j : ℝ) * t)) :
    0 < quad P.adj (cl3 (LM P.b 3 6 *ᵥ hs 3)) ∧
    4 * 9 * rmaxOf P.balls * rmaxOf P.balls * quad P.adj (cl3 (LM P.b 3 6 *ᵥ hs 3)) < 21 * P.D * P60 ∧
    3 * P.D * P.D ≤ 4 * R.D * quad P.adj (cl3 (LM P.b 3 6 *ᵥ hs 3)) ∧
    P.D * P.D ≤ quad P.adj (cl3 (LM P.b 3 6 *ᵥ hs 3)) * R.D +
      dist (dot (cl3 (LM P.b 3 6 *ᵥ hs 3)) P.ab) P.D * dist (dot (cl3 (LM P.b 3 6 *ᵥ hs 3)) P.ab) P.D ∧
    (∀ bl ∈ P.balls, ∀ u : ℤ, dist (dot (cl3 (LM P.b 3 6 *ᵥ hs 3)) bl.t) P40 ≤ 1024 * u →
      3 * (bl.r * bl.r) * quad P.adj (cl3 (LM P.b 3 6 *ᵥ hs 3)) < 1 * P.D * P60 + 3 * P.D * (u * u)) ∧
    (∀ i : Fin 3, ((LM P.b 3 6 *ᵥ hs 3) i).natAbs ≤ P.B.getD i 0) := by
  have F := node_lfacts6 R hR v hs hF h0 h1 N4 P hP
  obtain ⟨b0, b1, b2, hb3, l0, l1, l2, -, hG, hgl, hPadj, -, -, -⟩ := node_setup6 R hR hs h0 h1 N4 P hP
  obtain ⟨hspan, hdet, hPD0, hq, -, -⟩ := node_core6 R hR v hs hF h0 h1 N4 P hP
  have hP' := hP
  simp only [node3DataOK, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true, forceI_eq] at hP'
  have hab : P.ab = matVec (rows3 P.adj) (matVec P.b P.e) := by tauto
  have hballs : ∀ bl ∈ P.balls, ballOK P.b P.D P.wn bl = true := by tauto
  have hrpos : 0 < rmaxOf P.balls := by tauto
  have hbox : boxOK lvlNode (rows3 P.g) P.B (rmaxOf P.balls) = true := by tauto
  set c := LM P.b 3 6 *ᵥ hs 3 with hc
  have hN : Gen5.Flag.qN (LM P.b 3 6) (LM P.b 3 6 * (LM P.b 3 6)ᵀ).adjugate (hs (2 + 1)) = quad P.adj (cl3 c) :=
    hq c
  have hNpos := F.Npos v hF
  rw [hN] at hNpos
  -- ellipsoid
  obtain ⟨blm, hblm, hblr⟩ : ∃ bl ∈ P.balls, rmaxOf P.balls = bl.r := by
    rcases rmax_mem6 P.balls 0 with h | h
    · exfalso; rw [rmaxOf] at hrpos; omega
    · exact h
  have hell : 4 * 9 * rmaxOf P.balls * rmaxOf P.balls * quad P.adj (cl3 c) < 21 * P.D * P60 := by
    obtain ⟨x, hx, hρ, hball, -⟩ := node_ball_point6 R hR v hs hF h0 h1 N4 P hP blm (hballs blm hblm)
    have := F.ell v hv hF (1 / 6) hNL blm.r x hx hρ hball 21 9 (by norm_num)
      (by norm_num [Gen5.Flag.tailC, Finset.sum_range_succ])
    rw [hN] at this
    rw [hblr]; exact this
  -- KZ
  have hkz := F.kz v hF
  rw [hN] at hkz
  -- R+
  have hrp := F.rplus v hF
  rw [hN] at hrp
  have hdotab : (LM P.b 3 6 *ᵥ hs (2 + 1)) ⬝ᵥ ((LM P.b 3 6 * (LM P.b 3 6)ᵀ).adjugate *ᵥ
      (LM P.b 3 6 *ᵥ LV P.e 6)) = dot (cl3 c) P.ab := by
    have hle : P.e.length = 6 := by
      have := F.dm; clear this
      have hR' := hR
      simp only [repDataOK, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true] at hR'
      have lb : R.b.length = 4 := by tauto
      have lbr : ∀ r ∈ R.b, r.length = 6 := by tauto
      have hPe : P.e = vecMat P.y R.b := by tauto
      rw [hPe]; apply vecMat_length
      cases hb : R.b with
      | nil => rw [hb] at lb; simp at lb
      | cons y ys => exact lbr y (by simp [hb])
    have hw : ∀ i : Fin 3, (LM P.b 3 6 *ᵥ LV P.e 6) i = dot (P.b.getD i []) P.e := by
      intro i
      have hl : (P.b.getD i []).length = 6 := by rw [hb3]; fin_cases i <;> simp [l0, l1, l2]
      rw [dot_sum _ _ 6 hl hle]; rfl
    have hm : matVec P.b P.e = [dot b0 P.e, dot b1 P.e, dot b2 P.e] := by simp [matVec, hb3]
    have hw' : LM P.b 3 6 *ᵥ LV P.e 6 = ![dot b0 P.e, dot b1 P.e, dot b2 P.e] := by
      ext i; rw [hw]; fin_cases i <;> simp [hb3]
    rw [hab, hm, hG, adjugate_fin_three, hPadj, hgl, hw']
    generalize dot b0 P.e = w0
    generalize dot b1 P.e = w1
    generalize dot b2 P.e = w2
    generalize dot b0 b0 = g00
    generalize dot b0 b1 = g01
    generalize dot b0 b2 = g02
    generalize dot b1 b0 = g10
    generalize dot b1 b1 = g11
    generalize dot b1 b2 = g12
    generalize dot b2 b0 = g20
    generalize dot b2 b1 = g21
    generalize dot b2 b2 = g22
    simp [cl3, dot, matVec, rows3, adj3, dotProduct, mulVec, Fin.sum_univ_three, c]
    ring
  rw [hdotab] at hrp
  -- S
  have hS : ∀ bl ∈ P.balls, ∀ u : ℤ, dist (dot (cl3 c) bl.t) P40 ≤ 1024 * u →
      3 * (bl.r * bl.r) * quad P.adj (cl3 c) < 1 * P.D * P60 + 3 * P.D * (u * u) := by
    intro bl hbl u hu
    obtain ⟨x, hx, hρ, hball, hin⟩ := node_ball_point6 R hR v hs hF h0 h1 N4 P hP bl (hballs bl hbl)
    have := F.sball (by norm_num) v hv hF (1 / 6) hNL bl.r x hx hρ hball _ hin u hu 1 3 (by norm_num)
      (by norm_num [Gen5.Flag.tailC, Finset.sum_range_succ])
    rw [hN] at this
    exact this
  -- box
  have hboxc : ∀ i : Fin 3, (c i).natAbs ≤ P.B.getD i 0 := by
    intro i
    have hcs := Gen5.Flag.cs_n (LM P.b 3 6) _ hspan (by rw [hdet]; exact hPD0) (hs 3) i
    rw [hdet, hq] at hcs
    simp only [boxOK, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range, forceI_eq,
      decide_eq_true_eq] at hbox
    obtain ⟨hBl, hbB⟩ := hbox
    have hb := hbB i (by rw [hBl]; simp [rows3])
    have hGi : ((rows3 P.g).getD i []).getD i 0 = (LM P.b 3 6 * (LM P.b 3 6)ᵀ) i i := by
      rw [hG, hgl]; fin_cases i <;> simp [rows3]
    rw [hGi] at hb
    set g := (LM P.b 3 6 * (LM P.b 3 6)ᵀ) i i
    set r := rmaxOf P.balls
    set N := quad P.adj (cl3 c)
    set B1 : ℤ := ((P.B.getD i 0 : ℕ) : ℤ) + 1
    have hg0 : 0 ≤ g := by
      simp only [g, mul_apply, transpose_apply]; exact Finset.sum_nonneg fun _ _ => mul_self_nonneg _
    have hP60 : (0 : ℤ) < P60 := by norm_num [P60]
    have h1' : c i * c i * P.D * (36 * r * r) ≤ g * N * (36 * r * r) :=
      mul_le_mul_of_nonneg_right hcs (by positivity)
    have h2' : g * (36 * r * r * N) ≤ g * (21 * P.D * P60) := mul_le_mul_of_nonneg_left (by linarith) hg0
    have h3' : 21 * g * P60 * P.D < B1 * B1 * 4 * r * r * 9 * P.D := by
      have := mul_lt_mul_of_pos_right hb hPD0; simp only [lvlNode] at this; linarith
    have h4 : c i * c i < B1 * B1 := by
      by_contra hcc; push_neg at hcc
      have : B1 * B1 * (36 * r * r * P.D) ≤ c i * c i * (36 * r * r * P.D) :=
        mul_le_mul_of_nonneg_right hcc (by positivity)
      nlinarith
    have hB1 : 0 < B1 := by simp only [B1]; omega
    have := abs_lt_of_sq_lt_sq' (by nlinarith : c i ^ 2 < B1 ^ 2) hB1.le
    omega
  refine ⟨hNpos, hell, hkz, ?_, hS, hboxc⟩
  exact hrp

end Gen6

#print axioms Gen6.node_ball_point6
#print axioms Gen6.node_int6
