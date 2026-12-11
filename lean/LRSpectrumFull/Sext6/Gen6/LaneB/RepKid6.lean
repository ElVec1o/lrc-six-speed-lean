import LRSpectrumFull.Sext6.Gen6.LaneA.Level6
import LRSpectrumFull.Sext6.Gen6.LaneB.NodeTestsPf6
import LRSpectrumFull.Sext6.Gen6.LaneB.Nadm6

/-!
# Lane B, n = 6: rep-level child fates (dead / nadm / node) → `HKid`   (2026-12-10)

Rep level: `k = 1`, `d = 4` (`Bz = toM R.b 4 6`, `adj = toM R.adj 4 4`, lane A's `rep_lfacts`).
* `dead_rep6`: a `dead` child with `deadOK lvlRep` ⇒ `v` lonely (generic `dead_gen`, `s = 6`, S+ `21/9`).
* `nadm_rep6`: a `nadm` child ⇒ `v` in the span of the 3 rows of `M·R.b` (`plane_gen`, `d = 3`) ⇒ not admissible.
* `kid_sound6`: all three fates (node via `node_sound6''`).
-/

namespace Gen6.LB

open Gen6 Gen6L Gen6.Top Matrix

theorem VN_c4 (R : Rep6) (hs : ℕ → Fin 6 → ℤ) : VN 4 (c4 R hs) = Gen5.LM.toM R.b 4 6 *ᵥ hs 2 := by
  funext i; fin_cases i <;> rfl

theorem c4_length (R : Rep6) (hs : ℕ → Fin 6 → ℤ) : (c4 R hs).length = 4 := rfl

/-- generic `nadmOK` consequence, any number of rows -/
theorem nadm_colsN (r : ℕ) (bp : List (List Int)) (hl : bp.length = r) (h : nadmOK bp = true) (v : Fin 6 → ℤ)
    (a : Fin r → ℝ) (ha : ∀ j, (v j : ℝ) = ∑ i, a i * (Gen5.LM.toM bp r 6 i j : ℝ)) :
    (∃ j, v j = 0) ∨ ∃ j l, j ≠ l ∧ (v j).natAbs = (v l).natAbs := by
  have hcol : ∀ j : ℕ, ∀ i : Fin r, (col bp j).getD i 0 = Gen5.LM.toM bp r 6 i ⟨j % 6, Nat.mod_lt _ (by norm_num)⟩ ∨ 6 ≤ j := by
    intro j i
    by_cases hj : j < 6
    · left; rw [col_getD]; simp [Gen5.LM.toM, Nat.mod_eq_of_lt hj]
    · right; omega
  have hmem : ∀ j : ℕ, ∀ i : Fin r, (col bp j).getD i 0 ∈ col bp j := by
    intro j i
    have hi : (i : ℕ) < (col bp j).length := by rw [col_length, hl]; exact i.2
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; exact List.getElem_mem _
  have hent : ∀ (j : Fin 6) (i : Fin r), Gen5.LM.toM bp r 6 i j = (col bp j).getD i 0 := by
    intro j i; rw [col_getD]; rfl
  simp only [nadmOK, Bool.or_eq_true, List.any_eq_true, List.mem_range, List.all_eq_true, beq_iff_eq,
    Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨j, hj, hz⟩ | ⟨j, hj, l, hl', hjl, he⟩
  · left; refine ⟨⟨j, hj⟩, ?_⟩
    have := ha ⟨j, hj⟩
    rw [Finset.sum_eq_zero (fun i _ => by rw [hent, hz _ (hmem j i)]; simp)] at this
    exact_mod_cast this
  · right; refine ⟨⟨j, hj⟩, ⟨l, hl'⟩, by intro e; simp at e; omega, ?_⟩
    have hj' := ha ⟨j, hj⟩; have hl'' := ha ⟨l, hl'⟩
    rcases he with he | he
    · have : v ⟨j, hj⟩ = v ⟨l, hl'⟩ := by
        have : (v ⟨j, hj⟩ : ℝ) = v ⟨l, hl'⟩ := by
          rw [hj', hl'']; refine Finset.sum_congr rfl fun i _ => ?_
          rw [hent ⟨j, hj⟩, hent ⟨l, hl'⟩]; simp only; rw [he]
        exact_mod_cast this
      rw [this]
    · have : v ⟨j, hj⟩ = -v ⟨l, hl'⟩ := by
        have : (v ⟨j, hj⟩ : ℝ) = -(v ⟨l, hl'⟩ : ℝ) := by
          rw [hj', hl'', ← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun i _ => ?_
          rw [hent ⟨j, hj⟩, hent ⟨l, hl'⟩]; simp only; rw [he]
          have hi : (i : ℕ) < (col bp l).length := by rw [col_length, hl]; exact i.2
          simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hi,
            Option.map_some, Option.getD_some]
          push_cast; ring
        exact_mod_cast this
      rw [this, Int.natAbs_neg]

theorem rep_lists (R : Rep6) (hR : repDataOK R = true) :
    R.b.length = 4 ∧ (∀ r ∈ R.b, r.length = 6) ∧ R.adj.length = 4 ∧ (∀ r ∈ R.adj, r.length = 4) ∧
    R.g = gram R.b ∧ R.wn = (List.range 6).map (fun j => quadL R.adj (col R.b j)) := by
  simp only [repDataOK, adjOKL, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true] at hR
  refine ⟨by tauto, by tauto, by tauto, by tauto, by tauto, by tauto⟩

theorem quadL_eq6 (A : List (List Int)) (hA : A.length = 4) (hr : ∀ r ∈ A, r.length = 4)
    (c : List Int) (hc : c.length = 4) : Gen6.quadL A c = VN 4 c ⬝ᵥ (Gen5.LM.toM A 4 4 *ᵥ VN 4 c) :=
  Gen6.Top.quadL_eq A hA hr c hc

theorem col_VN4 (R : Rep6) (lb : R.b.length = 4) (j : Fin 6) :
    VN 4 (col R.b j) = fun i => Gen5.LM.toM R.b 4 6 i j := col_toM R.b lb j

/-- **dead child at the rep level** -/
theorem dead_rep6 (R : Rep6) (hR : repDataOK R = true) (v : Fin 6 → ℤ) (hv : v ≠ 0) (hs : ℕ → Fin 6 → ℤ)
    (hF : Gen5.Flag.IsFlag v hs) (h0 : hs 0 = VN 6 R.h1) (h1 : hs 1 = VN 6 R.h2) (tau : List Int)
    (hd : deadOK lvlRep R.b R.adj R.wn (c4 R hs) tau (quadL R.adj (c4 R hs)) = true) :
    ∃ t : ℝ, ∀ j, (1 : ℝ) / 6 ≤ Gen5.Flag.dZ ((v j : ℝ) * t) := by
  have F := rep_lfacts R hR hs h0 h1
  obtain ⟨lb, lbr, la, lar, -, hwn⟩ := rep_lists R hR
  set Bz := Gen5.LM.toM R.b 4 6
  set A := Gen5.LM.toM R.adj 4 4
  have hA : (Bz * Bzᵀ).adjugate = A := F.adj
  simp only [deadOK, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range, forceI_eq,
    decide_eq_true_eq] at hd
  obtain ⟨⟨hlt, hmod⟩, hj⟩ := hd
  rw [c4_length] at hlt
  have hN : quadL R.adj (c4 R hs) = (Bz *ᵥ hs 2) ⬝ᵥ (A *ᵥ (Bz *ᵥ hs 2)) := by
    rw [quadL_eq6 R.adj la lar _ (c4_length R hs), VN_c4]
  have htail : ∑ i ∈ Finset.Ico (1 + 2) (6 - 1), 1 / (4 * Gen5.Flag.mm hs i) ≤
      ((21 : ℤ) : ℝ) / (3 * ((9 : ℤ) : ℝ)) / Gen5.Flag.mm hs (1 + 1) := by
    rw [show Finset.Ico (1 + 2) (6 - 1) = {3, 4} by decide, Finset.sum_pair (by norm_num)]
    have k2 := Gen5.Flag.kz_step v hs hF 2 (by norm_num)
    have k3 := Gen5.Flag.kz_step v hs hF 3 (by norm_num)
    have m2 := Gen5.Flag.mm_pos v hs hF 2 (by norm_num)
    have m3 := Gen5.Flag.mm_pos v hs hF 3 (by norm_num)
    have m4 := Gen5.Flag.mm_pos v hs hF 4 (by norm_num)
    have a3 : 1 / (4 * Gen5.Flag.mm hs 3) ≤ 1 / (3 * Gen5.Flag.mm hs 2) := by
      rw [div_le_div_iff₀ (by linarith) (by linarith)]; linarith
    have a4 : 1 / (4 * Gen5.Flag.mm hs 4) ≤ 4 / (9 * Gen5.Flag.mm hs 2) := by
      rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
    have e : ((21 : ℤ) : ℝ) / (3 * ((9 : ℤ) : ℝ)) / Gen5.Flag.mm hs (1 + 1) =
        1 / (3 * Gen5.Flag.mm hs 2) + 4 / (9 * Gen5.Flag.mm hs 2) := by
      field_simp; norm_num
    rw [e]; linarith
  refine Gen5.Flag.dead_gen v hv hs hF 1 4 (by norm_num) (by norm_num) Bz F.perp
    (by rw [F.det]; exact F.Dpos) 6 (by norm_num) 21 9 (by norm_num) (by norm_num) htail (VN 4 tau) ?_ ?_
  · rw [dot_VN (n := 4) _ _ hlt, VN_c4] at hmod
    exact hmod
  · intro j
    obtain ⟨hd1, hd2⟩ := hj j j.2
    have ed : dist (dot tau (col R.b j)) P40 = Gen5.dist (VN 4 tau ⬝ᵥ fun i => Bz i j) P40 := by
      rw [dot_VN (n := 4) _ _ (by rw [col_length, lb]), col_VN4 R lb]; rfl
    have eq : dot (col R.b j) (matVec R.adj (c4 R hs)) = (fun i => Bz i j) ⬝ᵥ (A *ᵥ (Bz *ᵥ hs 2)) := by
      rw [dot_VN (n := 4) _ _ (by simp [matVec, la]), ← mulVec_toM R.adj la _ (c4_length R hs), VN_c4,
        col_VN4 R lb]
    have ew : R.wn.getD j 0 = (fun i => Bz i j) ⬝ᵥ (A *ᵥ fun i => Bz i j) := by
      rw [hwn]
      simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range j.2, Option.map_some,
        Option.getD_some]
      rw [quadL_eq6 R.adj la lar _ (by rw [col_length, lb]), col_VN4 R lb]
    rw [ed] at hd1 hd2
    rw [eq, ew, hN] at hd2
    rw [hA]
    refine ⟨hd1, ?_⟩
    simp only [lvlRep] at hd2
    have e2 : ((Bz *ᵥ hs (1 + 1)) ⬝ᵥ (A *ᵥ (Bz *ᵥ hs (1 + 1)))) = (Bz *ᵥ hs 2) ⬝ᵥ (A *ᵥ (Bz *ᵥ hs 2)) := rfl
    rw [e2]
    simp only [show Gen5.P40 = P40 from rfl]
    push_cast
    linear_combination hd2

theorem toM_MGMt (M b : List (List Int)) (lM : M.length = 3) (lMr : ∀ r ∈ M, r.length = 4) (lb : b.length = 4)
    (lbr : ∀ r ∈ b, r.length = 6) :
    Gen5.LM.toM (M.map fun r => M.map fun s => dot r (matVec (gram b) s)) 3 3 =
      Gen5.LM.toM M 3 4 * (Gen5.LM.toM b 4 6 * (Gen5.LM.toM b 4 6)ᵀ) * (Gen5.LM.toM M 3 4)ᵀ := by
  ext i j
  have hi : (i : ℕ) < M.length := by omega
  have hj : (j : ℕ) < M.length := by omega
  have ri := lMr _ (List.getElem_mem hi)
  have rj := lMr _ (List.getElem_mem hj)
  have e : (M.map fun r => M.map fun s => dot r (matVec (gram b) s)).getD i [] =
      M.map fun s => dot (M.getD i []) (matVec (gram b) s) := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  simp only [Gen5.LM.toM] at *
  rw [e]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hj, Option.map_some,
    Option.getD_some, List.getElem?_eq_getElem hi]
  rw [dot_VN (n := 4) _ _ (by simp [matVec, gram, lb]), ← mulVec_toM (m := 4) (gram b) (by simp [gram, lb]) _ rj]
  rw [← gram_toM b lb lbr]
  simp only [mul_apply, transpose_apply, dotProduct, mulVec, VN, Finset.sum_mul, Finset.mul_sum, Gen5.LM.toM,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj, Option.getD_some]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring

/-- **nadm child at the rep level**: `v` is not admissible. -/
theorem nadm_rep6 (R : Rep6) (hR : repDataOK R = true) (v : Fin 6 → ℤ) (hs : ℕ → Fin 6 → ℤ)
    (hF : Gen5.Flag.IsFlag v hs) (h0 : hs 0 = VN 6 R.h1) (h1 : hs 1 = VN 6 R.h2) (M : List (List Int))
    (hM : mOK R.g M (c4 R hs) (quadL R.adj (c4 R hs)) = true)
    (hna : nadmOK (M.map fun r => vecMat r R.b) = true) :
    (∃ j, v j = 0) ∨ ∃ j l, j ≠ l ∧ (v j).natAbs = (v l).natAbs := by
  have F := rep_lfacts R hR hs h0 h1
  obtain ⟨lb, lbr, la, lar, hg, -⟩ := rep_lists R hR
  set Bz := Gen5.LM.toM R.b 4 6
  obtain ⟨hMl, hMr, hMd⟩ := mOK_parts _ _ _ _ hM
  rw [c4_length] at hMl hMr
  have lM : M.length = 3 := by omega
  have hMc : Gen5.LM.toM M 3 4 *ᵥ (Bz *ᵥ hs (1 + 1)) = 0 := by
    have := LM_mulVec_zero M (c4 R hs) 3 4 lM (fun r hr => hMr r hr) (c4_length R hs)
    rw [← VN_c4]; convert this using 2
  have hMdet : (Gen5.LM.toM M 3 4 * (Bz * Bzᵀ) * (Gen5.LM.toM M 3 4)ᵀ).det =
      (Bz *ᵥ hs (1 + 1)) ⬝ᵥ ((Bz * Bzᵀ).adjugate *ᵥ (Bz *ᵥ hs (1 + 1))) := by
    rw [F.adj, ← toM_MGMt M R.b lM (fun r h => (hMr r h).1) lb lbr, ← hg]
    rw [lM] at hMd
    rw [← detL_eq 3 _ (by simp [lM]) (by intro r h; obtain ⟨x, -, rfl⟩ := List.mem_map.1 h; simp [lM]), hMd,
      quadL_eq6 R.adj la lar _ (c4_length R hs), VN_c4]
  obtain ⟨a, ha⟩ := Gen5.Flag.plane_gen v hs hF 1 3 (by norm_num) (by norm_num) Bz F.perp
    (by rw [F.det]; exact F.Dpos) (Gen5.LM.toM M 3 4) hMc hMdet
  refine nadm_colsN 3 _ (by simp [lM]) hna v a fun j => ?_
  rw [ha j, show Gen5.LM.toM (M.map fun r => vecMat r R.b) 3 6 = Gen5.LM.toM M 3 4 * Bz from
    LM_map_vecMat _ _ 3 4 6 (by norm_num) (fun r h => (hMr r h).1) lb lbr]

/-- **all rep-level child fates** (the body of lane A's `HKid kidExtra6`). -/
theorem kid_sound6 (R : Rep6) (hR : repDataOK R = true) (ch : Child6) (hX : kidExtra6 ch = true)
    (hc : child6OK R ch = true) (v : Fin 6 → ℤ) (hs : ℕ → Fin 6 → ℤ) (hF : Gen5.Flag.IsFlag v hs)
    (h0 : hs 0 = VN 6 R.h1) (h1 : hs 1 = VN 6 R.h2) (hcls : c4 R hs = ch.c) :
    Exc6 v ∨ Lonely6 v ∨ ¬ Adm6 v := by
  by_cases hA : Adm6 v
  swap; · exact Or.inr (Or.inr hA)
  have hv := adm6_ne_zero hA
  cases hk : ch.k with
  | node P => exact node_sound6'' R hR ch P hc hk hX v hs hF h0 h1 hcls
  | dead tau =>
    have hc' := hc
    simp only [child6OK, hk, forceI_eq, Bool.and_eq_true] at hc'
    rw [← hcls] at hc'
    exact Or.inr (Or.inl ((lonely6_iff_dZ v).2 (dead_rep6 R hR v hv hs hF h0 h1 tau hc'.2)))
  | nadm M =>
    have hc' := hc
    simp only [child6OK, hk, forceI_eq, Bool.and_eq_true] at hc'
    rw [← hcls] at hc'
    rcases nadm_rep6 R hR v hs hF h0 h1 M hc'.2.1 hc'.2.2 with ⟨j, hj⟩ | ⟨j, l, hjl, he⟩
    · exact absurd hj (hA.1 j)
    · exact absurd he (hA.2 j l hjl)

end Gen6.LB

#print axioms Gen6.LB.dead_rep6
#print axioms Gen6.LB.nadm_rep6
#print axioms Gen6.LB.kid_sound6
