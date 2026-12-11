import LRSpectrumFull.Sext6.Gen5.ListMat
import LRSpectrumFull.Sext6.Gen5.Ub5
import LRSpectrumFull.Sext6.Gen6.LaneA.TopSurv6
import LRSpectrumFull.Sext6.Gen6.LaneA.Fast6

/-!
# Gen6 lane A: soundness of the top-tree checker Top6 (port of Gen5/TopSound, 2026-12-10)

Part 1: list determinant `detL` agrees with `Matrix.det`.
-/

namespace Gen6.Top

open Matrix RealInnerProductSpace

theorem getD_eraseIdx (r : List Int) {m : ℕ} (hr : r.length = m + 1) (j : Fin (m + 1)) (k : Fin m) :
    (r.eraseIdx j).getD k 0 = r.getD (j.succAbove k) 0 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eraseIdx, Fin.succAbove]
  split_ifs with h1 h2 h2 <;> simp_all [Fin.lt_def] <;> omega

theorem sign_eq (j : ℕ) : (if j % 2 = 0 then (1 : ℤ) else -1) = (-1) ^ j := by
  rcases Nat.even_or_odd j with h | h
  · rw [h.neg_one_pow, if_pos (Nat.even_iff.1 h)]
  · rw [h.neg_one_pow, if_neg (by have := Nat.odd_iff.1 h; omega)]

theorem detL_eq : ∀ (m : ℕ) (rows : List (List Int)), rows.length = m → (∀ r ∈ rows, r.length = m) →
    detL m rows = (Gen5.LM.toM rows m m).det
  | 0, rows, _, _ => by simp [detL]
  | m + 1, rows, hl, hr => by
    rw [← Gen5.LM.detF_eq, detL, Gen5.LM.detF, ← List.map_coe_finRange_eq_range, List.map_map, Fin.sum_univ_def]
    congr 1
    refine List.map_congr_left fun j _ => ?_
    simp only [Function.comp_apply, sign_eq]
    have h0 : (rows.headD []).getD j 0 = Gen5.LM.toM rows (m + 1) (m + 1) 0 j := by
      cases rows with
      | nil => simp at hl
      | cons r rs => rfl
    rw [h0, detL_eq m _ (by simp [hl]) ?_, ← Gen5.LM.detF_eq]
    · congr 1; congr 1
      funext i k
      have hi : 1 + (i : ℕ) < rows.length := by omega
      have hrr := getD_eraseIdx rows[1 + (i : ℕ)] (hr _ (List.getElem_mem hi)) j k
      simp only [Gen5.LM.toM, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_drop, Fin.val_succ,
        show (i : ℕ) + 1 = 1 + i by omega, List.getElem?_eq_getElem hi, Option.map_some, Option.getD_some] at hrr ⊢
      exact hrr
    · intro r hr'
      obtain ⟨r0, hr0, rfl⟩ := List.mem_map.1 hr'
      have := hr r0 (List.mem_of_mem_drop hr0)
      rw [List.length_eraseIdx_of_lt (by omega)]; omega

/-! ## Part 2: lists as vectors and matrices -/

def VN (n : ℕ) (l : List Int) : Fin n → ℤ := fun j => l.getD j 0

theorem dot_eq_range : ∀ (l1 l2 : List Int),
    dot l1 l2 = ∑ j ∈ Finset.range l2.length, l1.getD j 0 * l2.getD j 0
  | [], l2 => by simp [dot]
  | _ :: _, [] => by simp [dot]
  | a :: as, b :: bs => by
    rw [dot, dot_eq_range as bs, List.length_cons, Finset.sum_range_succ']
    simp [add_comm]

theorem dot_VN {n : ℕ} (l1 l2 : List Int) (h2 : l2.length = n) : dot l1 l2 = VN n l1 ⬝ᵥ VN n l2 := by
  rw [dot_eq_range, h2, dotProduct, ← Fin.sum_univ_eq_sum_range (fun j => l1.getD j 0 * l2.getD j 0)]
  rfl

theorem toM_row {m k : ℕ} (b : List (List Int)) (i : Fin m) : (fun j => Gen5.LM.toM b m k i j) = VN k (b.getD i []) := rfl

theorem getD_mem {b : List (List Int)} {m : ℕ} (hb : b.length = m) (i : Fin m) : b.getD i [] ∈ b := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; exact List.getElem_mem _

theorem mulVec_toM {m k : ℕ} (b : List (List Int)) (hb : b.length = m) (x : List Int) (hx : x.length = k) :
    Gen5.LM.toM b m k *ᵥ VN k x = VN m (matVec b x) := by
  funext i
  simp only [mulVec, VN, matVec]
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem (by omega : (i : ℕ) < b.length),
    Option.map_some, Option.getD_some, dot_VN _ _ hx]
  congr 1
  funext j; simp [Gen5.LM.toM, VN, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : (i : ℕ) < b.length)]

theorem gram_toM {m k : ℕ} (b : List (List Int)) (hb : b.length = m) (hr : ∀ r ∈ b, r.length = k) :
    Gen5.LM.toM (gram b) m m = Gen5.LM.toM b m k * (Gen5.LM.toM b m k)ᵀ := by
  ext i j
  have hi : (i : ℕ) < b.length := by omega
  have hj : (j : ℕ) < b.length := by omega
  simp only [Gen5.LM.toM, gram, mul_apply, transpose_apply, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj, Option.map_some, Option.getD_some]
  rw [dot_VN _ _ (hr _ (List.getElem_mem hj))]
  simp [dotProduct, VN, List.getD_eq_getElem?_getD]

theorem col_toM {m : ℕ} (b : List (List Int)) (hb : b.length = m) (j : ℕ) :
    VN m (col b j) = fun i : Fin m => (b.getD i []).getD j 0 := by
  funext i
  have hi : (i : ℕ) < b.length := by omega
  simp [VN, col, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]

theorem adj_of_mul {m : ℕ} (G A : Matrix (Fin m) (Fin m) ℤ) (h : G * A = G.det • (1 : Matrix (Fin m) (Fin m) ℤ))
    (hd : G.det ≠ 0) : A = G.adjugate := by
  have e : G.adjugate * (G * A) = G.adjugate * (G * G.adjugate) := by rw [h, mul_adjugate]
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, adjugate_mul, smul_mul, smul_mul, Matrix.one_mul,
    Matrix.one_mul] at e
  ext i j
  have := congrFun (congrFun e i) j
  simp only [smul_apply, smul_eq_mul] at this
  exact mul_left_cancel₀ hd this

theorem quadL_eq {m : ℕ} (A : List (List Int)) (hA : A.length = m) (hr : ∀ r ∈ A, r.length = m)
    (c : List Int) (hc : c.length = m) : quadL A c = VN m c ⬝ᵥ (Gen5.LM.toM A m m *ᵥ VN m c) := by
  rw [quadL, dot_VN (n := m) _ _ (by simp [matVec, hA]), mulVec_toM A hA c hc]

/-! ## Part 3: the data of a depth-1 node -/

abbrev Bz (T : TNode) : Matrix (Fin 5) (Fin 6) ℤ := Gen5.LM.toM T.b 5 6
abbrev Am (T : TNode) : Matrix (Fin 5) (Fin 5) ℤ := Gen5.LM.toM T.adj 5 5

structure NodeFacts (T : TNode) : Prop where
  lh : T.h1.length = 6
  le : T.e.length = 6
  lb : T.b.length = 5
  lr : ∀ r ∈ T.b, r.length = 6
  la : T.adj.length = 5
  lar : ∀ r ∈ T.adj, r.length = 5
  perp : Bz T *ᵥ VN 6 T.h1 = 0
  det : (Bz T * (Bz T)ᵀ).det = T.D
  Dpos : 0 < T.D
  adj : (Bz T * (Bz T)ᵀ).adjugate = Am T
  rinv : Bz T * Gen5.LM.toM T.X 6 5 = 1
  eh : VN 6 T.e ⬝ᵥ VN 6 T.h1 = 1
  dm : T.D * (VN 6 T.e ⬝ᵥ VN 6 T.e) - (Bz T *ᵥ VN 6 T.e) ⬝ᵥ (Am T *ᵥ (Bz T *ᵥ VN 6 T.e)) = 1
  wn : ∀ j : Fin 6, T.wn.getD j 0 = (fun i => Bz T i j) ⬝ᵥ (Am T *ᵥ fun i => Bz T i j)

theorem node_facts (T : TNode) (hT : nodeCore T = true) : NodeFacts T := by
  simp only [nodeCore, perpOK, rightInvOK, adjOKL, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
    List.all_eq_true, List.mem_range, forceI_eq] at hT
  obtain ⟨⟨⟨⟨⟨⟨⟨lh, lb⟩, hrow⟩, ⟨⟨lX, lXr⟩, hX⟩⟩, le⟩, heh⟩, hdm⟩, hrest⟩ := hT
  obtain ⟨⟨⟨⟨⟨⟨hD, hDpos⟩, ⟨⟨⟨lG, la⟩, lar⟩, hadj⟩⟩, hwn⟩, -⟩, -⟩, -⟩ := hrest
  have lr : ∀ r ∈ T.b, r.length = 6 := fun r h => (hrow r h).1
  have lgr : ∀ r ∈ gram T.b, r.length = 5 := by
    intro r hr; obtain ⟨r0, -, rfl⟩ := List.mem_map.1 hr; simp [lb]
  have lgl : (gram T.b).length = 5 := by simp [gram, lb]
  have hG : Gen5.LM.toM (gram T.b) 5 5 = Bz T * (Bz T)ᵀ := gram_toM T.b lb lr
  have eD : (Bz T * (Bz T)ᵀ).det = T.D := by rw [hD, detL_eq 5 _ lgl lgr, hG]
  have hmul : Bz T * (Bz T)ᵀ * Am T = (Bz T * (Bz T)ᵀ).det • (1 : Matrix (Fin 5) (Fin 5) ℤ) := by
    rw [eD, ← hG]
    ext i j
    have h := hadj i i.2 j j.2
    rw [dot_VN (n := 5) _ _ (by simp [col, la]), col_toM T.adj la] at h
    rw [mul_apply, smul_apply, one_apply, smul_eq_mul]
    simp only [dotProduct, VN] at h
    simp only [Gen5.LM.toM, Am]
    rw [h]; split_ifs with h1 h2 h2 <;> simp_all [Fin.ext_iff]
  have hgm : ∀ (X : List (List Int)) (j x : ℕ), (X.map fun row => row.getD j 0).getD x 0 = (X.getD x []).getD j 0 := by
    intro X j x
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
    cases X[x]? <;> simp
  exact {
    lh := lh, le := le, lb := lb, lr := lr, la := la, lar := lar
    perp := by
      rw [mulVec_toM T.b lb T.h1 lh]; funext i
      have := (hrow _ (getD_mem lb i)).2
      simp only [VN, matVec, Pi.zero_apply, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_eq_getElem (by omega : (i : ℕ) < T.b.length), Option.map_some, Option.getD_some] at this ⊢
      simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : (i : ℕ) < T.b.length)] using this
    det := eD
    Dpos := hDpos
    adj := (adj_of_mul _ _ hmul (by rw [eD]; exact hDpos.ne')).symm
    rinv := by
      ext i j
      have h := hX i i.2 j j.2
      rw [dot_VN (n := 6) _ _ (by simp [lX])] at h
      rw [mul_apply, one_apply]
      simp only [dotProduct, VN, hgm] at h
      rw [show (if i = j then (1 : ℤ) else 0) = if (i : ℕ) = j then 1 else 0 by simp [Fin.ext_iff]]
      exact h
    eh := by rw [← dot_VN _ _ lh]; exact heh
    dm := by
      rw [← dot_VN _ _ le, mulVec_toM T.b lb T.e le, ← quadL_eq T.adj la lar _ (by simp [matVec, lb])]
      exact hdm
    wn := by
      intro j
      rw [hwn, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range j.2, Option.map_some,
        Option.getD_some, quadL_eq T.adj la lar _ (by simp [col, lb]), col_toM T.b lb]
      rfl }


/-! ## Part 3b: Gen6 copies of small helpers -/

theorem rmax_mem : ∀ (bs : List Ball) (a : Int),
    bs.foldl (fun m bl => max m bl.r) a = a ∨ ∃ bl ∈ bs, bs.foldl (fun m bl => max m bl.r) a = bl.r
  | [], a => Or.inl rfl
  | b :: bs, a => by
    rcases rmax_mem bs (max a b.r) with h | ⟨bl, hbl, h⟩
    · simp only [List.foldl_cons, h]
      rcases max_choice a b.r with h' | h'
      · exact Or.inl h'
      · exact Or.inr ⟨b, List.mem_cons_self .., h'⟩
    · exact Or.inr ⟨bl, List.mem_cons_of_mem _ hbl, by simpa using h⟩

theorem P60_real : ((P60 : ℤ) : ℝ) = 2 ^ 60 := by norm_num [P60]
theorem P20_real : ((P20 : ℤ) : ℝ) = 2 ^ 20 := by norm_num [P20]

theorem two_dist_le (x D : Int) (hD : 0 < D) : 0 ≤ dist x D ∧ 2 * dist x D ≤ D := by
  have h0 := Int.emod_nonneg x hD.ne'
  have h1 := Int.emod_lt_of_pos x hD
  unfold dist
  constructor
  · exact le_min h0 (by omega)
  · rcases min_choice (x % D) (D - x % D) with h | h <;> rw [h] <;>
      [have := min_le_right (x % D) (D - x % D); have := min_le_left (x % D) (D - x % D)] <;> omega

/-! ## Part 8: the listed `h₂` differs from the flag's by a multiple of `h₁` -/

theorem emb_inj (x y : Fin 6 → ℤ) (h : Gen5.Flag.emb x = Gen5.Flag.emb y) : x = y := by
  funext i
  have := congrArg (fun p : Gen5.Flag.E 6 => p i) h
  simpa [Gen5.Flag.emb] using this

/-- generic form: any `Bz` spanning `(Lsp hs 1)ᗮ` (from `LFacts.span` at the top node). -/
theorem h2_shift (T : TNode) (hN : NodeFacts T) (hs : ℕ → Fin 6 → ℤ)
    (hspan : Submodule.span ℝ (Set.range fun i => Gen5.Flag.tl (((Bz T).map (Int.cast : ℤ → ℝ)) i)) =
      (Gen5.Flag.Lsp hs 1)ᗮ)
    (h0 : hs 0 = VN 6 T.h1) (h2 : Fin 6 → ℤ) (he : Bz T *ᵥ h2 = Bz T *ᵥ hs 1) :
    ∃ z : ℤ, hs 1 = h2 + z • hs 0 := by
  set y := hs 1 - h2
  have hy : Bz T *ᵥ y = 0 := by simp only [y, mulVec_sub, he, sub_self]
  have hL := Gen5.Flag.ker_of_span hs 0 (Bz T) hspan y hy
  rw [Gen5.Flag.Lsp_succ, Gen5.Flag.Lsp_zero, sup_bot_eq, Submodule.mem_span_singleton] at hL
  obtain ⟨q, hq⟩ := hL
  set z : ℤ := ∑ i, VN 6 T.e i * y i
  have hz : q = z := by
    have h1 := congrArg (fun p => ⟪Gen5.Flag.emb (VN 6 T.e), p⟫) hq
    simp only [inner_smul_right, Gen5.Flag.inner_emb] at h1
    have h2' : (∑ i, VN 6 T.e i * hs 0 i : ℤ) = 1 := by rw [h0]; exact hN.eh
    rw [h2', Int.cast_one, mul_one] at h1
    exact h1
  refine ⟨z, ?_⟩
  have : y = z • hs 0 := emb_inj _ _ (by rw [← hq, hz, Gen5.Flag.emb_smul])
  rw [← this]; simp [y]

/-! ## Part 9: the witness as a signed permutation -/

theorem permOK_facts (perm : List Nat) (sg : List Int) (h : permOK perm sg = true) :
    perm.length = 6 ∧ (∀ x ∈ perm, x < 6) ∧ perm.Nodup ∧ sg.length = 6 ∧ ∀ x ∈ sg, x * x = 1 := by
  simp only [permOK, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

def permFun (perm : List Nat) (h5 : perm.length = 6) (hlt : ∀ x ∈ perm, x < 6) (i : Fin 6) : Fin 6 :=
  ⟨perm[(i : ℕ)]'(by omega), hlt _ (List.getElem_mem _)⟩

theorem permFun_inj (perm : List Nat) (h5 : perm.length = 6) (hlt : ∀ x ∈ perm, x < 6) (hnd : perm.Nodup) :
    Function.Injective (permFun perm h5 hlt) := by
  intro i j hij
  simp only [permFun, Fin.mk.injEq] at hij
  exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).1 hij)

noncomputable def spOf (perm : List Nat) (sg : List Int) (h : permOK perm sg = true) : Gen5.Flag.SP 6 :=
  have hf := permOK_facts perm sg h
  { σ := Equiv.ofBijective _ (Finite.injective_iff_bijective.1 (permFun_inj perm hf.1 hf.2.1 hf.2.2.1))
    s := fun i => sg.getD i 0
    hs := fun i => by
      have hi : (i : ℕ) < sg.length := by rw [hf.2.2.2.1]; exact i.2
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
      exact hf.2.2.2.2 _ (List.getElem_mem hi) }

theorem spOf_act (perm : List Nat) (sg : List Int) (h : permOK perm sg = true) (x : List Int) :
    (spOf perm sg h).act (VN 6 x) = VN 6 (act perm sg x) := by
  have hf := permOK_facts perm sg h
  funext i
  simp only [Gen5.Flag.SP.act, spOf, Equiv.ofBijective_apply, permFun, VN, act]
  have hp : (i : ℕ) < perm.length := by omega
  simp [List.getD_eq_getElem?_getD, i.2, List.getElem?_eq_getElem hp]

theorem VN_lin (eps a : ℤ) (r1 r2 : List Int) :
    VN 6 ((List.range 6).map fun i => eps * r2.getD i 0 + a * r1.getD i 0) = eps • VN 6 r2 + a • VN 6 r1 := by
  funext i
  simp only [VN, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range i.2, Option.map_some, Option.getD_some]

/-! ## Part 11: the root -/

theorem dZ_le_half (a : ℝ) : Gen5.Flag.dZ a ≤ 1 / 2 := by
  unfold Gen5.Flag.dZ
  rcases le_total (Int.fract a) (1 / 2) with h | h
  · exact (min_le_left _ _).trans h
  · exact (min_le_right _ _).trans (by linarith)

theorem dZ_nonneg (a : ℝ) : 0 ≤ Gen5.Flag.dZ a := by
  unfold Gen5.Flag.dZ
  exact le_min (Int.fract_nonneg a) (by linarith [Int.fract_lt_one a])

/-- root clauses (n = 6, threshold 1/6, ball centre (1/2,…), ρ = 1/3, tail C₄ = 175/81):
with `N = |h₁|²` and `u` as in `rootS`, `(16 N P60 − 144 u²)·81 < 144·P60·175` and `3888 N < 84348`. -/
theorem root_bounds (v : Fin 6 → ℤ) (hv : v ≠ 0) (hs : ℕ → Fin 6 → ℤ) (hF : Gen5.Flag.IsFlag v hs)
    (hNL : ¬ ∃ t : ℝ, ∀ j, (1 : ℝ) / 6 ≤ Gen5.Flag.dZ ((v j : ℝ) * t)) :
    let N : ℤ := ∑ i, hs 0 i * hs 0 i
    let u : ℤ := (dist (∑ i, hs 0 i * (P40 / 2)) P40 + 1023) / 1024
    (16 * N * P60 - 144 * u * u) * 81 < 144 * P60 * 175 ∧ 3888 * N < 84348 := by
  intro N u
  set x : Gen5.Flag.E 6 := WithLp.toLp 2 (fun _ => (1 / 2 : ℝ))
  have hL0 : Gen5.Flag.Lsp hs 0 = ⊥ := Gen5.Flag.Lsp_zero hs
  have hm0 : Gen5.Flag.mm hs 0 = (N : ℝ) := by
    rw [Gen5.Flag.mm, Gen5.Flag.proj, Submodule.starProjection_eq_self_iff.2 (by rw [hL0, Submodule.bot_orthogonal_eq_top]; trivial)]
    rw [← real_inner_self_eq_norm_sq, Gen5.Flag.inner_emb]
  have hmpos := Gen5.Flag.mm_pos v hs hF 0 (by norm_num)
  have hk0 := Gen5.Flag.kz_step v hs hF 0 (by norm_num)
  have hk1 := Gen5.Flag.kz_step v hs hF 1 (by norm_num)
  have hk2 := Gen5.Flag.kz_step v hs hF 2 (by norm_num)
  have hm1 := Gen5.Flag.mm_pos v hs hF 1 (by norm_num)
  have hm2 := Gen5.Flag.mm_pos v hs hF 2 (by norm_num)
  have hk3 := Gen5.Flag.kz_step v hs hF 3 (by norm_num)
  have hm3 := Gen5.Flag.mm_pos v hs hF 3 (by norm_num)
  have hm4 := Gen5.Flag.mm_pos v hs hF 4 (by norm_num)
  have hsum3 : 1 / (4 * Gen5.Flag.mm hs 1) + 1 / (4 * Gen5.Flag.mm hs 2) + 1 / (4 * Gen5.Flag.mm hs 3) +
      1 / (4 * Gen5.Flag.mm hs 4) ≤ 175 / (81 * Gen5.Flag.mm hs 0) := by
    have a1 : 1 / (4 * Gen5.Flag.mm hs 1) ≤ 1 / (3 * Gen5.Flag.mm hs 0) := by
      apply one_div_le_one_div_of_le (by positivity); linarith
    have a2 : 1 / (4 * Gen5.Flag.mm hs 2) ≤ 4 / (9 * Gen5.Flag.mm hs 0) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
    have a3 : 1 / (4 * Gen5.Flag.mm hs 3) ≤ 16 / (27 * Gen5.Flag.mm hs 0) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
    have a4 : 1 / (4 * Gen5.Flag.mm hs 4) ≤ 64 / (81 * Gen5.Flag.mm hs 0) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
    have : 1 / (3 * Gen5.Flag.mm hs 0) + 4 / (9 * Gen5.Flag.mm hs 0) + 16 / (27 * Gen5.Flag.mm hs 0) +
        64 / (81 * Gen5.Flag.mm hs 0) = 175 / (81 * Gen5.Flag.mm hs 0) := by
      field_simp; ring
    linarith
  -- the alive test fails
  have hball : ∀ j : Fin 6, (1 / 3 : ℝ) * ‖(Gen5.Flag.Lsp hs 0)ᗮ.starProjection (EuclideanSpace.single j (1 : ℝ))‖ ≤
      Gen5.Flag.dZ (x j) - 1 / 6 := by
    intro j
    rw [Submodule.starProjection_eq_self_iff.2 (by rw [hL0, Submodule.bot_orthogonal_eq_top]; trivial)]
    simp only [EuclideanSpace.norm_single, norm_one, x]
    have : Gen5.Flag.dZ (1 / 2) = 1 / 2 := by
      unfold Gen5.Flag.dZ
      rw [show (1 / 2 : ℝ) = ((1 : ℤ) : ℝ) / ((2 : ℕ) : ℝ) by norm_num, Int.fract_div_intCast_eq_div_intCast_mod]
      norm_num
    show 1 / 3 * 1 ≤ Gen5.Flag.dZ (1 / 2) - 1 / 6
    rw [this]; norm_num
  have hS : ¬ (Gen5.Flag.dZ ⟪Gen5.Flag.emb (hs 0), x⟫ ^ 2 / Gen5.Flag.mm hs 0 +
      ∑ i ∈ Finset.Ico (0 + 1) (6 - 1), 1 / (4 * Gen5.Flag.mm hs i) ≤ (1 / 3 : ℝ) ^ 2) := fun h =>
    hNL (Gen5.Flag.alive_lonely_S v hv hs hF 0 (by norm_num) x (fun i hi => absurd hi (by omega)) _ _ (by norm_num)
      hball h)
  rw [show (0 : ℕ) + 1 = 1 from rfl, show (6 : ℕ) - 1 = 5 from rfl, Finset.sum_Ico_succ_top (by norm_num),
    Finset.sum_Ico_succ_top (by norm_num), Finset.sum_Ico_succ_top (by norm_num),
    Finset.sum_Ico_succ_top (by norm_num), Finset.Ico_self,
    Finset.sum_empty, zero_add] at hS
  push_neg at hS
  set d := Gen5.Flag.dZ ⟪Gen5.Flag.emb (hs 0), x⟫
  have hd0 := dZ_nonneg ⟪Gen5.Flag.emb (hs 0), x⟫
  have hd1 := dZ_le_half ⟪Gen5.Flag.emb (hs 0), x⟫
  have hN : (0 : ℝ) < N := hm0 ▸ hmpos
  -- 81 N < 729 d² + 1575
  have key : 81 * (N : ℝ) < 729 * d ^ 2 + 1575 := by
    have h1 : (1 / 3 : ℝ) ^ 2 < d ^ 2 / N + 175 / (81 * N) := by rw [← hm0]; linarith
    have h2 : d ^ 2 / N + 175 / (81 * N) = (81 * d ^ 2 + 175) / (81 * N) := by field_simp
    rw [h2, lt_div_iff₀ (by positivity)] at h1
    nlinarith
  -- d = dist / 2^40
  set Tt : ℤ := ∑ i, hs 0 i * (P40 / 2)
  have hdx : d = (dist Tt P40 : ℝ) / 2 ^ 40 := by
    have e : ⟪Gen5.Flag.emb (hs 0), x⟫ = (Tt : ℝ) / ((2 ^ 40 : ℕ) : ℝ) := by
      rw [Gen5.Flag.inner_emb_apply]
      simp only [x, Tt, P40]
      push_cast
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun i _ => by ring
    simp only [d]
    rw [e, Gen5.Flag.dZ_intdiv _ _ (by norm_num)]
    norm_num [P40]
    rfl
  have hd0' : 0 ≤ dist Tt P40 := (two_dist_le Tt P40 (by norm_num [P40])).1
  have hdu : dist Tt P40 ≤ 1024 * u := by simp only [u, Tt]; omega
  have hdu' : d ≤ (u : ℝ) / 2 ^ 30 := by
    rw [hdx, div_le_div_iff₀ (by positivity) (by positivity)]
    have : (dist Tt P40 : ℝ) ≤ 1024 * u := by exact_mod_cast hdu
    nlinarith
  constructor
  · have h3 : 81 * (N : ℝ) * 2 ^ 60 < 729 * (u : ℝ) ^ 2 + 1575 * 2 ^ 60 := by
      have : d ^ 2 ≤ ((u : ℝ) / 2 ^ 30) ^ 2 := pow_le_pow_left₀ hd0 hdu' 2
      rw [div_pow] at this
      have h4 : d ^ 2 * 2 ^ 60 ≤ (u : ℝ) ^ 2 := by
        rw [le_div_iff₀ (by positivity)] at this; nlinarith
      nlinarith
    have : (((16 * N * P60 - 144 * u * u) * 81 : ℤ) : ℝ) < ((144 * P60 * 175 : ℤ) : ℝ) := by
      push_cast; rw [P60_real]; nlinarith
    exact_mod_cast this
  · have : (3888 * N : ℝ) < 84348 := by nlinarith
    exact_mod_cast this

/-! ## Part 12: sorting `h₁`, the candidate list, the fates -/

theorem exists_sort (h : Fin 6 → ℤ) : ∃ g : Gen5.Flag.SP 6, (∀ i, 0 ≤ g.act h i) ∧
    ∀ k k' : Fin 6, (k' : ℕ) = k + 1 → g.act h k' ≤ g.act h k := by
  obtain ⟨π, -, hπ⟩ := Gen5.Sort.exists_sorting_perm (m := 6) id (fun _ _ h => h) h
  refine ⟨⟨π, fun i => if h (π i) < 0 then -1 else 1, fun i => by dsimp only; split_ifs <;> norm_num⟩, ?_, ?_⟩
  · intro i; simp only [Gen5.Flag.SP.act]; split_ifs with hh <;> linarith
  · intro k k' hk
    have e : ∀ i, (⟨π, fun i => if h (π i) < 0 then -1 else 1, fun i => by dsimp only; split_ifs <;> norm_num⟩ : Gen5.Flag.SP 6).act h i
        = |h (π i)| := by
      intro i; simp only [Gen5.Flag.SP.act]; split_ifs with hh
      · rw [abs_of_neg hh]; ring
      · rw [abs_of_nonneg (not_lt.1 hh)]; ring
    rw [e, e]; exact hπ k k' hk

def L5 (c : Fin 6 → ℤ) : List Int := [c 0, c 1, c 2, c 3, c 4, c 5]

theorem VN_L5 (c : Fin 6 → ℤ) : VN 6 (L5 c) = c := by
  funext i; fin_cases i <;> rfl

theorem prim0 (v : Fin 6 → ℤ) (hs : ℕ → Fin 6 → ℤ) (hF : Gen5.Flag.IsFlag v hs) (g : ℤ) (w : Fin 6 → ℤ)
    (h : hs 0 = g • w) : g ∣ 1 := by
  have hg : g ≠ 0 := by
    intro hg0
    apply Gen5.Flag.proj_ne_zero v hs hF 0 (by norm_num)
    have e0 : Gen5.Flag.emb (0 : Fin 6 → ℤ) = 0 := by ext; simp [Gen5.Flag.emb]
    rw [h, hg0, zero_smul, e0, Gen5.Flag.proj, map_zero]
  have hwL : w ∈ Gen5.Flag.Lrel v := by
    have := hF.mem 0 (by norm_num)
    simp only [Gen5.Flag.Lrel, Set.mem_setOf_eq, h, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum] at this ⊢
    exact (mul_eq_zero.1 this).resolve_left hg
  obtain ⟨c, hc⟩ := Gen5.Flag.emb_flag v hs hF w hwL
  set i0 : Fin (6 - 1) := ⟨0, by norm_num⟩
  have e : ∑ i, ((g : ℝ) * c i) • Gen5.Flag.emb (hs i) = ∑ i, (if i = i0 then (1 : ℝ) else 0) • Gen5.Flag.emb (hs i) := by
    rw [← Gen5.Flag.emb_single hs i0, show hs i0 = hs 0 from rfl, h, Gen5.Flag.emb_smul, hc, Finset.smul_sum]
    simp only [smul_smul]
  have := congrFun (Gen5.Flag.coef_eq hF.indep _ _ e) i0
  simp at this
  exact ⟨c i0, by exact_mod_cast this.symm⟩

theorem gcd_dvd_L5 (c : Fin 6 → ℤ) (i : Fin 6) : (gcdL (L5 c) : ℤ) ∣ c i := by
  have h : gcdL (L5 c) = Nat.gcd (Nat.gcd (Nat.gcd (Nat.gcd (Nat.gcd (c 0).natAbs (c 1).natAbs) (c 2).natAbs)
      (c 3).natAbs) (c 4).natAbs) (c 5).natAbs := by simp [gcdL, L5]
  rw [h, Int.natCast_dvd]
  fin_cases i
  · exact (Nat.gcd_dvd_left _ _).trans ((Nat.gcd_dvd_left _ _).trans ((Nat.gcd_dvd_left _ _).trans ((Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _))))
  · exact (Nat.gcd_dvd_left _ _).trans ((Nat.gcd_dvd_left _ _).trans ((Nat.gcd_dvd_left _ _).trans ((Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right _ _))))
  · exact (Nat.gcd_dvd_left _ _).trans ((Nat.gcd_dvd_left _ _).trans ((Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right _ _)))
  · exact (Nat.gcd_dvd_left _ _).trans ((Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right _ _))
  · exact (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right _ _)
  · exact Nat.gcd_dvd_right _ _

theorem rootS_of (h : Fin 6 → ℤ) (hb : (16 * (∑ i, h i * h i) * P60 - 144 *
      ((dist (∑ i, h i * (P40 / 2)) P40 + 1023) / 1024) * ((dist (∑ i, h i * (P40 / 2)) P40 + 1023) / 1024)) * 81
      < 144 * P60 * 175) : rootS (L5 h) = true := by
  simp only [rootS, forceI_eq, decide_eq_true_eq, sqn]
  have e1 : dot (L5 h) (L5 h) = ∑ i, h i * h i := by simp [L5, dot, Fin.sum_univ_six]; ring
  have e2 : dot (L5 h) (List.replicate 6 (P40 / 2)) = ∑ i, h i * (P40 / 2) := by
    simp [L5, dot, Fin.sum_univ_six, List.replicate]; ring
  rw [e1, e2]; exact hb

/-- `fateOK` with the node check abstracted (the SWAR variant swaps `nodeOK` for `nodeOKS`) -/
def fateOKG (nodeP : TNode → Bool) : Fate → Bool
  | .sroot h => !rootS h
  | .nadm h => rootS h && h.filter (· != 0) == [1, 1]
  | .node T => rootS T.h1 && nodeP T

theorem fateOK_eq_G (repH : List (List Int × List Int)) (f : Fate) : fateOK repH f = fateOKG (nodeOK repH) f := by
  cases f <;> rfl

/-- Main theorem of the top tree, with the depth-1 node clause `hnode` as a hypothesis
(to be discharged from `LFacts (k = 0, d = 5)`, FABLE_PROOF §5). -/
theorem top_sound_gen (repH : List (List Int × List Int)) (nodeP : TNode → Bool) (fs : List Fate)
    (hfs : fs.map fateH1 = h1Cands) (hok : fs.all (fateOKG nodeP) = true) (v : Fin 6 → ℤ) (hv0 : ∀ i, v i ≠ 0)
    (hvd : ∀ i j, i ≠ j → (v i).natAbs ≠ (v j).natAbs)
    (hNL : ¬ ∃ t : ℝ, ∀ j, (1 : ℝ) / 6 ≤ Gen5.Flag.dZ ((v j : ℝ) * t))
    (hnode : ∀ T : TNode, nodeP T = true → ∀ v1 : Fin 6 → ℤ, v1 ≠ 0 → ∀ hs : ℕ → Fin 6 → ℤ,
      Gen5.Flag.IsFlag v1 hs → hs 0 = VN 6 T.h1 → (¬ ∃ t : ℝ, ∀ j, (1 : ℝ) / 6 ≤ Gen5.Flag.dZ ((v1 j : ℝ) * t)) →
      ∃ p ∈ repH, ∃ g2 : Gen5.Flag.SP 6, ∃ hs' : ℕ → Fin 6 → ℤ, Gen5.Flag.IsFlag (g2.act v1) hs' ∧
        hs' 0 = VN 6 p.1 ∧ hs' 1 = VN 6 p.2) :
    ∃ p ∈ repH, ∃ g1 g2 : Gen5.Flag.SP 6, ∃ hs : ℕ → Fin 6 → ℤ, Gen5.Flag.IsFlag (g2.act (g1.act v)) hs ∧
      hs 0 = VN 6 p.1 ∧ hs 1 = VN 6 p.2 := by
  have hv : v ≠ 0 := fun h => hv0 0 (by rw [h]; rfl)
  obtain ⟨hs0, hF0⟩ := Gen5.Flag.flag_exists v hv
  obtain ⟨g1, hpos, hdec⟩ := exists_sort (hs0 0)
  set v1 := g1.act v
  set hs := fun i => g1.act (hs0 i)
  have hF : Gen5.Flag.IsFlag v1 hs := Gen5.Flag.flag_act g1 v hs0 hF0
  have hv1 : v1 ≠ 0 := by
    intro h; apply hv0 (g1.σ 0)
    have := congrFun h 0
    simp only [v1, Gen5.Flag.SP.act, Pi.zero_apply, mul_eq_zero] at this
    rcases this with h1 | h1
    · have := g1.hs 0; rw [h1] at this; simp at this
    · exact h1
  have hNL1 : ¬ ∃ t : ℝ, ∀ j, (1 : ℝ) / 6 ≤ Gen5.Flag.dZ ((v1 j : ℝ) * t) := by
    rw [Gen5.Flag.lonely_act]; exact hNL
  have hv10 : ∀ i, v1 i ≠ 0 := by
    intro i h
    simp only [v1, Gen5.Flag.SP.act, mul_eq_zero] at h
    rcases h with h | h
    · have := g1.hs i; rw [h] at this; simp at this
    · exact hv0 _ h
  have hv1d : ∀ i j, i ≠ j → (v1 i).natAbs ≠ (v1 j).natAbs := by
    intro i j hij
    have hsi : ∀ i, (g1.s i).natAbs = 1 := fun i => by
      rcases Int.eq_one_or_neg_one_of_mul_eq_one (g1.hs i) with h | h <;> simp [h]
    simp only [v1, Gen5.Flag.SP.act, Int.natAbs_mul, hsi, one_mul]
    exact hvd _ _ (fun h => hij (g1.σ.injective h))
  obtain ⟨hS, hB⟩ := root_bounds v1 hv1 hs hF hNL1
  set h1 := hs 0
  set l1 := L5 h1
  have hl1 : VN 6 l1 = h1 := VN_L5 h1
  -- h₁ is in the candidate list
  have hN : 3888 * (∑ i, h1 i * h1 i) < 84348 := hB
  have hsq : ∀ i, h1 i * h1 i ≤ ∑ i, h1 i * h1 i := fun i =>
    Finset.single_le_sum (f := fun i => h1 i * h1 i) (fun j _ => mul_self_nonneg _) (Finset.mem_univ i)
  have hle8 : ∀ i, h1 i ≤ 4 := fun i => by nlinarith [hsq i, hpos i]
  have hgcd : gcdL l1 = 1 := by
    set G := gcdL l1
    have hw : h1 = (G : ℤ) • fun i => h1 i / G := by
      funext i; simp only [Pi.smul_apply, smul_eq_mul]; exact (Int.mul_ediv_cancel' (gcd_dvd_L5 h1 i)).symm
    have := Int.eq_one_of_dvd_one (by positivity) (prim0 v1 hs hF G _ hw)
    exact_mod_cast this
  have hrel : ∑ i, h1 i * v1 i = 0 := hF.mem 0 (by norm_num)
  have d1 : h1 1 ≤ h1 0 := hdec 0 1 rfl
  have d2 : h1 2 ≤ h1 1 := hdec 1 2 rfl
  have d3 : h1 3 ≤ h1 2 := hdec 2 3 rfl
  have d4 : h1 4 ≤ h1 3 := hdec 3 4 rfl
  have d5 : h1 5 ≤ h1 4 := hdec 4 5 rfl
  have p4 : 0 ≤ h1 4 := hpos 4
  have p5 : 0 ≤ h1 5 := hpos 5
  have h10 : h1 0 ≠ 0 := by
    intro h0
    have : ∀ i, h1 i = 0 := by
      intro i; fin_cases i <;> first | exact h0 | (show h1 1 = 0; omega) | (show h1 2 = 0; omega) | (show h1 3 = 0; omega) | (show h1 4 = 0; omega) | (show h1 5 = 0; omega)
    apply Gen5.Flag.proj_ne_zero v1 hs hF 0 (by norm_num)
    have hz : hs 0 = 0 := funext this
    have e0 : Gen5.Flag.emb (0 : Fin 6 → ℤ) = 0 := by ext; simp [Gen5.Flag.emb]
    rw [hz, e0, Gen5.Flag.proj, map_zero]
  have h11 : h1 1 ≠ 0 := by
    intro h1z
    have hz : ∀ i : Fin 6, i ≠ 0 → h1 i = 0 := by
      intro i hi; fin_cases i <;> first | exact absurd rfl hi | (show h1 1 = 0; omega) | (show h1 2 = 0; omega) | (show h1 3 = 0; omega) | (show h1 4 = 0; omega) | (show h1 5 = 0; omega)
    rw [Fin.sum_univ_six, hz 1 (by decide), hz 2 (by decide), hz 3 (by decide), hz 4 (by decide), hz 5 (by decide)] at hrel
    simp at hrel
    rcases hrel with h | h
    · exact h10 h
    · exact hv10 0 h
  have hmem : l1 ∈ h1Cands := by
    simp only [h1Cands, List.mem_filter, List.mem_flatMap, List.mem_map, List.mem_range]
    have hr : ∀ i, ∃ a < 5, ((a : ℕ) : ℤ) = h1 i := fun i => ⟨(h1 i).toNat, by have := hle8 i; omega,
      by have : 0 ≤ h1 i := hpos i; omega⟩
    obtain ⟨a0, ha0, e0⟩ := hr 0
    obtain ⟨a1, ha1, e1⟩ := hr 1
    obtain ⟨a2, ha2, e2⟩ := hr 2
    obtain ⟨a3, ha3, e3⟩ := hr 3
    obtain ⟨a4, ha4, e4⟩ := hr 4
    obtain ⟨a5, ha5, e5⟩ := hr 5
    refine ⟨⟨_, ⟨a0, ha0, e0⟩, _, ⟨a1, ha1, e1⟩, _, ⟨a2, ha2, e2⟩, _, ⟨a3, ha3, e3⟩, _, ⟨a4, ha4, e4⟩,
      _, ⟨a5, ha5, e5⟩, rfl⟩, ?_⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
    refine ⟨⟨⟨?_, ?_⟩, hgcd⟩, ?_⟩
    · simp [nonincL, l1, L5]; omega
    · simp only [rootB, decide_eq_true_eq, sqn]
      have : dot l1 l1 = ∑ i, h1 i * h1 i := by simp [l1, L5, dot, Fin.sum_univ_six]; ring
      rw [this]; exact hN
    · have hl : l1 = h1 0 :: h1 1 :: [h1 2, h1 3, h1 4, h1 5] := rfl
      have b0 : (h1 0 != 0) = true := by simpa using h10
      have b1 : (h1 1 != 0) = true := by simpa using h11
      rw [hl]; simp only [List.filter, b0, b1, List.length_cons]; omega
  -- its fate
  rw [← hfs] at hmem
  obtain ⟨f, hf, hfe⟩ := List.mem_map.1 hmem
  have hfok := List.all_eq_true.1 hok f hf
  have hrS : rootS l1 = true := rootS_of h1 hS
  cases f with
  | sroot h =>
    simp only [fateH1] at hfe; subst hfe
    simp [fateOKG, hrS] at hfok
  | nadm h =>
    simp only [fateH1] at hfe; subst hfe
    simp only [fateOKG, Bool.and_eq_true, beq_iff_eq] at hfok
    have hf := hfok.2
    have hl : l1 = [h1 0, h1 1, h1 2, h1 3, h1 4, h1 5] := rfl
    rw [hl] at hf
    have b0 : (h1 0 != 0) = true := by simpa using h10
    have b1 : (h1 1 != 0) = true := by simpa using h11
    have e : h1 = VN 6 [1, 1, 0, 0, 0, 0] := by
      rcases (show h1 2 = 0 ∨ 0 < h1 2 by omega) with z2 | z2
      · have z3 : h1 3 = 0 := by omega
        have z4 : h1 4 = 0 := by omega
        have z5 : h1 5 = 0 := by omega
        simp only [List.filter, b0, b1, z2, z3, z4, z5, bne_self_eq_false, List.cons.injEq] at hf
        funext i; fin_cases i <;> simp [VN, hf.1, hf.2, z2, z3, z4, z5]
      · exfalso
        have z2' : h1 2 ≠ 0 := by omega
        have b2 : (h1 2 != 0) = true := by simpa using z2'
        simp only [List.filter, b0, b1, b2, List.cons.injEq] at hf
        exact List.cons_ne_nil _ _ hf.2.2
    rw [e] at hrel
    simp [VN, Fin.sum_univ_six] at hrel
    exfalso
    apply hv1d 0 1 (by decide)
    have : v1 1 = -v1 0 := by linarith
    rw [this, Int.natAbs_neg]
  | node T =>
    simp only [fateH1] at hfe
    simp only [fateOKG, Bool.and_eq_true] at hfok
    obtain ⟨p, hp, g2, hs', hF', e0, e1⟩ := hnode T hfok.2 v1 hv1 hs hF (by rw [hfe, hl1]) hNL1
    exact ⟨p, hp, g1, g2, hs', hF', e0, e1⟩

theorem top_sound_of (repH : List (List Int × List Int)) (fs : List Fate) (hfs : fs.map fateH1 = h1Cands)
    (hok : fs.all (fateOK repH) = true) (v : Fin 6 → ℤ) (hv0 : ∀ i, v i ≠ 0)
    (hvd : ∀ i j, i ≠ j → (v i).natAbs ≠ (v j).natAbs)
    (hNL : ¬ ∃ t : ℝ, ∀ j, (1 : ℝ) / 6 ≤ Gen5.Flag.dZ ((v j : ℝ) * t))
    (hnode : ∀ T : TNode, nodeOK repH T = true → ∀ v1 : Fin 6 → ℤ, v1 ≠ 0 → ∀ hs : ℕ → Fin 6 → ℤ,
      Gen5.Flag.IsFlag v1 hs → hs 0 = VN 6 T.h1 → (¬ ∃ t : ℝ, ∀ j, (1 : ℝ) / 6 ≤ Gen5.Flag.dZ ((v1 j : ℝ) * t)) →
      ∃ p ∈ repH, ∃ g2 : Gen5.Flag.SP 6, ∃ hs' : ℕ → Fin 6 → ℤ, Gen5.Flag.IsFlag (g2.act v1) hs' ∧
        hs' 0 = VN 6 p.1 ∧ hs' 1 = VN 6 p.2) :
    ∃ p ∈ repH, ∃ g1 g2 : Gen5.Flag.SP 6, ∃ hs : ℕ → Fin 6 → ℤ, Gen5.Flag.IsFlag (g2.act (g1.act v)) hs ∧
      hs 0 = VN 6 p.1 ∧ hs 1 = VN 6 p.2 :=
  top_sound_gen repH (nodeOK repH) fs hfs
    (by rw [List.all_eq_true] at hok ⊢; intro f hf; rw [← fateOK_eq_G]; exact hok f hf) v hv0 hvd hNL hnode

#print axioms top_sound_of
#print axioms top_sound_gen
#print axioms root_bounds
#print axioms rootS_of
#print axioms h2_shift
#print axioms spOf_act
#print axioms prim0

end Gen6.Top
