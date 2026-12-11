import LRSpectrumFull.Sext6.Gen5.ListMat
import LRSpectrumFull.Sext6.Gen5.Ub5
import LRSpectrumFull.Sext6.Gen5.Top

/-!
# Gen5: soundness of the top-tree checker (2026-12-10)

Part 1: list determinant `detL` agrees with `Matrix.det`.
-/

namespace Gen5.Top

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
    detL m rows = (LM.toM rows m m).det
  | 0, rows, _, _ => by simp [detL]
  | m + 1, rows, hl, hr => by
    rw [← LM.detF_eq, detL, LM.detF, ← List.map_coe_finRange_eq_range, List.map_map, Fin.sum_univ_def]
    congr 1
    refine List.map_congr_left fun j _ => ?_
    simp only [Function.comp_apply, sign_eq]
    have h0 : (rows.headD []).getD j 0 = LM.toM rows (m + 1) (m + 1) 0 j := by
      cases rows with
      | nil => simp at hl
      | cons r rs => rfl
    rw [h0, detL_eq m _ (by simp [hl]) ?_, ← LM.detF_eq]
    · congr 1; congr 1
      funext i k
      have hi : 1 + (i : ℕ) < rows.length := by omega
      have hrr := getD_eraseIdx rows[1 + (i : ℕ)] (hr _ (List.getElem_mem hi)) j k
      simp only [LM.toM, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_drop, Fin.val_succ,
        show (i : ℕ) + 1 = 1 + i by omega, List.getElem?_eq_getElem hi, Option.map_some, Option.getD_some] at hrr ⊢
      exact hrr
    · intro r hr'
      obtain ⟨r0, hr0, rfl⟩ := List.mem_map.1 hr'
      have := hr r0 (List.mem_of_mem_drop hr0)
      rw [List.length_eraseIdx_of_lt (by omega)]; omega

/-! ## Part 2: lists as vectors and matrices -/

def VN (n : ℕ) (l : List Int) : Fin n → ℤ := fun j => l.getD j 0

theorem dot_VN {n : ℕ} (l1 l2 : List Int) (h2 : l2.length = n) : dot l1 l2 = VN n l1 ⬝ᵥ VN n l2 := by
  rw [dot_eq_range, h2, dotProduct, ← Fin.sum_univ_eq_sum_range (fun j => l1.getD j 0 * l2.getD j 0)]
  rfl

theorem toM_row {m k : ℕ} (b : List (List Int)) (i : Fin m) : (fun j => LM.toM b m k i j) = VN k (b.getD i []) := rfl

theorem getD_mem {b : List (List Int)} {m : ℕ} (hb : b.length = m) (i : Fin m) : b.getD i [] ∈ b := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; exact List.getElem_mem _

theorem mulVec_toM {m k : ℕ} (b : List (List Int)) (hb : b.length = m) (x : List Int) (hx : x.length = k) :
    LM.toM b m k *ᵥ VN k x = VN m (matVec b x) := by
  funext i
  simp only [mulVec, VN, matVec]
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem (by omega : (i : ℕ) < b.length),
    Option.map_some, Option.getD_some, dot_VN _ _ hx]
  congr 1
  funext j; simp [LM.toM, VN, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : (i : ℕ) < b.length)]

theorem gram_toM {m k : ℕ} (b : List (List Int)) (hb : b.length = m) (hr : ∀ r ∈ b, r.length = k) :
    LM.toM (gram b) m m = LM.toM b m k * (LM.toM b m k)ᵀ := by
  ext i j
  have hi : (i : ℕ) < b.length := by omega
  have hj : (j : ℕ) < b.length := by omega
  simp only [LM.toM, gram, mul_apply, transpose_apply, List.getD_eq_getElem?_getD, List.getElem?_map,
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
    (c : List Int) (hc : c.length = m) : quadL A c = VN m c ⬝ᵥ (LM.toM A m m *ᵥ VN m c) := by
  rw [quadL, dot_VN (n := m) _ _ (by simp [matVec, hA]), mulVec_toM A hA c hc]

/-! ## Part 3: the data of a depth-1 node -/

abbrev Bz (T : TNode) : Matrix (Fin 4) (Fin 5) ℤ := LM.toM T.b 4 5
abbrev Am (T : TNode) : Matrix (Fin 4) (Fin 4) ℤ := LM.toM T.adj 4 4

structure NodeFacts (T : TNode) : Prop where
  lh : T.h1.length = 5
  le : T.e.length = 5
  lb : T.b.length = 4
  lr : ∀ r ∈ T.b, r.length = 5
  la : T.adj.length = 4
  lar : ∀ r ∈ T.adj, r.length = 4
  perp : Bz T *ᵥ VN 5 T.h1 = 0
  det : (Bz T * (Bz T)ᵀ).det = T.D
  Dpos : 0 < T.D
  adj : (Bz T * (Bz T)ᵀ).adjugate = Am T
  rinv : Bz T * LM.toM T.X 5 4 = 1
  eh : VN 5 T.e ⬝ᵥ VN 5 T.h1 = 1
  dm : T.D * (VN 5 T.e ⬝ᵥ VN 5 T.e) - (Bz T *ᵥ VN 5 T.e) ⬝ᵥ (Am T *ᵥ (Bz T *ᵥ VN 5 T.e)) = 1
  wn : ∀ j : Fin 5, T.wn.getD j 0 = (fun i => Bz T i j) ⬝ᵥ (Am T *ᵥ fun i => Bz T i j)

theorem node_facts (T : TNode) (hT : nodeCore T = true) : NodeFacts T := by
  simp only [nodeCore, perpOK, rightInvOK, adjOKL, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
    List.all_eq_true, List.mem_range, forceI_eq] at hT
  obtain ⟨⟨⟨⟨⟨⟨⟨lh, lb⟩, hrow⟩, ⟨⟨lX, lXr⟩, hX⟩⟩, le⟩, heh⟩, hdm⟩, hrest⟩ := hT
  obtain ⟨⟨⟨⟨⟨⟨hD, hDpos⟩, ⟨⟨⟨lG, la⟩, lar⟩, hadj⟩⟩, hwn⟩, -⟩, -⟩, -⟩ := hrest
  have lr : ∀ r ∈ T.b, r.length = 5 := fun r h => (hrow r h).1
  have lgr : ∀ r ∈ gram T.b, r.length = 4 := by
    intro r hr; obtain ⟨r0, -, rfl⟩ := List.mem_map.1 hr; simp [lb]
  have lgl : (gram T.b).length = 4 := by simp [gram, lb]
  have hG : LM.toM (gram T.b) 4 4 = Bz T * (Bz T)ᵀ := gram_toM T.b lb lr
  have eD : (Bz T * (Bz T)ᵀ).det = T.D := by rw [hD, detL_eq 4 _ lgl lgr, hG]
  have hmul : Bz T * (Bz T)ᵀ * Am T = (Bz T * (Bz T)ᵀ).det • (1 : Matrix (Fin 4) (Fin 4) ℤ) := by
    rw [eD, ← hG]
    ext i j
    have h := hadj i i.2 j j.2
    rw [dot_VN (n := 4) _ _ (by simp [col, la]), col_toM T.adj la] at h
    rw [mul_apply, smul_apply, one_apply, smul_eq_mul]
    simp only [dotProduct, VN] at h
    simp only [LM.toM, Am]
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
      rw [dot_VN (n := 5) _ _ (by simp [lX])] at h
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

/-! ## Part 4: generic ball point (any number `d` of basis rows) -/

abbrev Rr {d : ℕ} (Bz : Matrix (Fin d) (Fin 5) ℤ) : Matrix (Fin d) (Fin 5) ℝ := Bz.map (Int.cast : ℤ → ℝ)

theorem ball_point_gen {d : ℕ} (b : List (List Int)) (lb : b.length = d) (lr : ∀ r ∈ b, r.length = 5)
    (K : Submodule ℝ (Flag.E 5))
    (hspan : Submodule.span ℝ (Set.range fun i => Flag.tl (Rr (LM.toM b d 5) i)) = K)
    (D : ℤ) (hD : 0 < D) (eD : (LM.toM b d 5 * (LM.toM b d 5)ᵀ).det = D) (wn : List Int)
    (hwn : ∀ j : Fin 5, wn.getD j 0 = (fun i => LM.toM b d 5 i j) ⬝ᵥ
      ((LM.toM b d 5 * (LM.toM b d 5)ᵀ).adjugate *ᵥ fun i => LM.toM b d 5 i j))
    (bl : Ball) (hb : ballOK b D wn bl = true) :
    ∃ x : Flag.E 5, x ∈ K ∧ 0 ≤ (bl.r : ℝ) / 2 ^ 30 ∧
      (∀ j : Fin 5, (bl.r : ℝ) / 2 ^ 30 *
        ‖K.starProjection (EuclideanSpace.single j (1 : ℝ))‖ ≤ Flag.dZ (x j) - 1 / 5) ∧
      ∀ y : Fin 5 → ℤ, ⟪Flag.emb y, x⟫ = ((VN d bl.t ⬝ᵥ (LM.toM b d 5 *ᵥ y) : ℤ) : ℝ) / 2 ^ 40 := by
  set Bz := LM.toM b d 5
  simp only [ballOK, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true, List.mem_range,
    forceI_eq] at hb
  obtain ⟨⟨⟨hr0, hlt⟩, _⟩, hj⟩ := hb
  rw [lb] at hlt
  set B : Matrix (Fin d) (Fin 5) ℝ := Rr Bz
  set tv : Fin d → ℝ := fun i => (VN d bl.t i : ℝ)
  set x : Flag.E 5 := (1 / 2 ^ 40 : ℝ) • Flag.tl (Bᵀ *ᵥ tv)
  have hxo : x ∈ K := by
    refine Submodule.smul_mem _ _ ?_
    rw [Flag.tl_mulVec_transpose, ← hspan]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hcol : ∀ j : Fin 5, dot bl.t (col b j) = ∑ i, VN d bl.t i * Bz i j := by
    intro j
    rw [dot_VN (n := d) _ _ (by simp [col, lb]), col_toM b lb]; rfl
  have hxj : ∀ j : Fin 5, x j = ((dot bl.t (col b j) : ℤ) : ℝ) / 2 ^ 40 := by
    intro j
    rw [hcol]
    simp [x, Flag.tl, B, tv, mulVec, dotProduct, transpose_apply, Rr]
    rw [Finset.mul_sum, Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hDr : (0 : ℝ) < D := by exact_mod_cast hD
  refine ⟨x, hxo, by positivity, fun j => ?_, fun y => ?_⟩
  · obtain ⟨ha, hle⟩ := hj j j.2
    set a := 5 * dist (dot bl.t (col b ↑j)) P40 - P40
    have hw : ‖K.starProjection (EuclideanSpace.single j (1 : ℝ))‖ ^ 2 = (wn.getD j 0 : ℝ) / D := by
      have e : EuclideanSpace.single j (1 : ℝ) = Flag.tl fun i => (((Pi.single j 1 : Fin 5 → ℤ) i : ℤ) : ℝ) := by
        ext i; simp [Flag.tl, EuclideanSpace.single, Pi.single_apply]
      rw [e, Flag.norm_proj_int Bz _ hspan (by rw [eD]; exact hD), eD, hwn]
      simp
      rfl
    have hdz : Flag.dZ (x j) - 1 / 5 = (a : ℝ) / (5 * 2 ^ 40) := by
      rw [hxj, show ((2 : ℝ) ^ 40) = ((2 ^ 40 : ℕ) : ℝ) by norm_num, Flag.dZ_intdiv _ _ (by norm_num)]
      simp only [a, P40]; push_cast; ring
    rw [hdz]
    have hapos : (0 : ℝ) < a := by exact_mod_cast ha
    have hle' : (bl.r : ℝ) * bl.r * 25 * 2 ^ 20 * wn.getD j 0 ≤ (a : ℝ) * a * D := by
      have := hle; rw [← P20_real]; exact_mod_cast this
    apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (two_ne_zero)).1
    rw [mul_pow, hw]
    rw [div_pow, div_pow, mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  · rw [Flag.inner_emb_apply]
    simp only [x, PiLp.smul_apply, Flag.tl, smul_eq_mul, B, tv, mulVec, dotProduct, transpose_apply, map_apply, Rr]
    push_cast
    simp only [Finset.mul_sum, Finset.sum_div]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring

/-! ## Part 5: a flag through a depth-1 node -/

theorem isUnit_gram {d : ℕ} (Bz : Matrix (Fin d) (Fin 5) ℤ) (hD : 0 < (Bz * Bzᵀ).det) :
    IsUnit ((Rr Bz) * (Rr Bz)ᵀ).det := by
  have : (Rr Bz) * (Rr Bz)ᵀ = (Int.castRingHom ℝ).mapMatrix (Bz * Bzᵀ) := by
    ext i j; simp [mul_apply, transpose_apply, Rr]
  rw [this, ← RingHom.map_det]
  exact isUnit_iff_ne_zero.2 (by simp; exact hD.ne')

theorem inner_row {d : ℕ} (Bz : Matrix (Fin d) (Fin 5) ℤ) (i : Fin d) (y : Fin 5 → ℤ) :
    ⟪Flag.tl (Rr Bz i), Flag.emb y⟫ = ((Bz *ᵥ y) i : ℝ) := by
  rw [Flag.emb_eq, Flag.inner_tl]; simp [dotProduct, mulVec, Rr]

theorem node_span (T : TNode) (hN : NodeFacts T) (v : Fin 5 → ℤ) (hs : ℕ → Fin 5 → ℤ)
    (hF : Flag.IsFlag v hs) (h0 : hs 0 = VN 5 T.h1) :
    Submodule.span ℝ (Set.range fun i => Flag.tl (Rr (Bz T) i)) = (Flag.Lsp hs 1)ᗮ := by
  refine Flag.rows_span v hs hF 0 (by norm_num) (d := 4) (by norm_num) _
    (isUnit_gram _ (by rw [hN.det]; exact hN.Dpos)) fun i j hj => ?_
  have : j = 0 := by omega
  subst this
  rw [inner_row, h0, hN.perp]; simp

theorem node_mm1 (T : TNode) (hN : NodeFacts T) (v : Fin 5 → ℤ) (hs : ℕ → Fin 5 → ℤ)
    (hF : Flag.IsFlag v hs) (h0 : hs 0 = VN 5 T.h1) :
    Flag.mm hs 1 = (((Bz T *ᵥ hs 1) ⬝ᵥ (Am T *ᵥ (Bz T *ᵥ hs 1)) : ℤ) : ℝ) / T.D := by
  rw [Flag.mm, Flag.proj, Flag.emb_eq, Flag.norm_proj_int (Bz T) _ (node_span T hN v hs hF h0)
    (by rw [hN.det]; exact hN.Dpos), hN.adj, hN.det]

theorem node_rplus (T : TNode) (hN : NodeFacts T) (v : Fin 5 → ℤ) (hs : ℕ → Fin 5 → ℤ)
    (hF : Flag.IsFlag v hs) (h0 : hs 0 = VN 5 T.h1) :
    T.D * T.D ≤ (Bz T *ᵥ hs 1) ⬝ᵥ (Am T *ᵥ (Bz T *ᵥ hs 1)) +
      dist ((Bz T *ᵥ hs 1) ⬝ᵥ (Am T *ᵥ (Bz T *ᵥ VN 5 T.e))) T.D *
      dist ((Bz T *ᵥ hs 1) ⬝ᵥ (Am T *ᵥ (Bz T *ᵥ VN 5 T.e))) T.D := by
  have key := Flag.rplus_link_int v hs hF 0 (by norm_num) (Bz T) (node_span T hN v hs hF h0)
    (by rw [hN.det]; exact hN.Dpos) (VN 5 T.e) (fun j hj => absurd hj (by omega))
    (by rw [h0]; have := hN.eh; simpa [dotProduct] using this)
    (Flag.proj_ne_zero v hs hF 0 (by norm_num)) (Flag.proj_ne_zero v hs hF 1 (by norm_num))
    (by rw [hN.adj, hN.det, hN.dm]; norm_num)
  rw [hN.adj, hN.det, hN.dm, mul_one] at key
  exact key

theorem node_prim (T : TNode) (hN : NodeFacts T) (v : Fin 5 → ℤ) (hs : ℕ → Fin 5 → ℤ)
    (hF : Flag.IsFlag v hs) (h0 : hs 0 = VN 5 T.h1) (g : ℤ) (w : Fin 4 → ℤ)
    (hc : Bz T *ᵥ hs 1 = g • w) : g ∣ 1 :=
  Flag.prim_child v hs hF 0 (by norm_num) (Bz T) _ hN.rinv
    (Flag.ker_of_span hs 0 (Bz T) (node_span T hN v hs hF h0)) g w hc

theorem node_core_balls (T : TNode) (hT : nodeCore T = true) :
    (∀ bl ∈ T.balls, ballOK T.b T.D T.wn bl = true) ∧ 0 < rmaxOf T.balls ∧
    box1OK T (gram T.b) (rmaxOf T.balls) = true := by
  simp only [nodeCore, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, forceI_eq] at hT
  exact ⟨hT.2.1.1.2, hT.2.1.2, hT.2.2⟩

/-- **Lemma 14.2 and (S) at a depth-1 node.** -/
theorem node_balls (T : TNode) (hT : nodeCore T = true) (v : Fin 5 → ℤ) (hv : v ≠ 0) (hs : ℕ → Fin 5 → ℤ)
    (hF : Flag.IsFlag v hs) (h0 : hs 0 = VN 5 T.h1)
    (hNL : ¬ ∃ t : ℝ, ∀ j, (1 : ℝ) / 5 ≤ Flag.dZ ((v j : ℝ) * t)) :
    4 * rmaxOf T.balls * rmaxOf T.balls * ((Bz T *ᵥ hs 1) ⬝ᵥ (Am T *ᵥ (Bz T *ᵥ hs 1))) * 9 < 37 * T.D * P60 ∧
    ∀ bl ∈ T.balls, (bl.r * bl.r * ((Bz T *ᵥ hs 1) ⬝ᵥ (Am T *ᵥ (Bz T *ᵥ hs 1))) -
      ((dist (VN 4 bl.t ⬝ᵥ (Bz T *ᵥ hs 1)) P40 + 1023) / 1024) *
      ((dist (VN 4 bl.t ⬝ᵥ (Bz T *ᵥ hs 1)) P40 + 1023) / 1024) * T.D) * 9 < T.D * P60 * 7 := by
  have hN := node_facts T hT
  obtain ⟨hballs, hrpos, -⟩ := node_core_balls T hT
  have hspan := node_span T hN v hs hF h0
  have hRD := hN.Dpos
  have hRDr : (0 : ℝ) < T.D := by exact_mod_cast hRD
  set c := Bz T *ᵥ hs 1
  set N := c ⬝ᵥ (Am T *ᵥ c)
  have hm1 : Flag.mm hs 1 = (N : ℝ) / T.D := node_mm1 T hN v hs hF h0
  have hmpos := Flag.mm_pos v hs hF 1 (by norm_num)
  have hk1 := Flag.kz_step v hs hF 1 (by norm_num)
  have hk2 := Flag.kz_step v hs hF 2 (by norm_num)
  have hNr : (0 : ℝ) < N := by
    rw [hm1] at hmpos; exact (div_pos_iff_of_pos_right hRDr).1 hmpos
  have hbp : ∀ bl ∈ T.balls, _ := fun bl hbl =>
    ball_point_gen T.b hN.lb hN.lr _ hspan T.D hRD hN.det T.wn (by rw [hN.adj]; exact hN.wn) bl (hballs bl hbl)
  have hint : ∀ x ∈ (Flag.Lsp hs 1)ᗮ, ∀ i < 1, ∃ z : ℤ, ⟪Flag.emb (hs i), x⟫ = z := fun x hx i hi =>
    ⟨0, by rw [Int.cast_zero]; exact Submodule.inner_right_of_mem_orthogonal (Flag.mem_Lsp_of_lt hs hi) hx⟩
  have e2 : 1 / (4 * Flag.mm hs 2) ≤ 1 / (3 * Flag.mm hs 1) := by
    apply one_div_le_one_div_of_le (by positivity); linarith
  have e3 : 1 / (4 * Flag.mm hs 3) ≤ 4 / (9 * Flag.mm hs 1) := by
    rw [div_le_div_iff₀ (by have := Flag.mm_pos v hs hF 3 (by norm_num); positivity) (by positivity)]
    nlinarith
  constructor
  · by_contra hcon
    push_neg at hcon
    obtain ⟨bl, hbl, hblr⟩ : ∃ bl ∈ T.balls, rmaxOf T.balls = bl.r := by
      rcases rmax_mem T.balls 0 with h | h
      · exfalso; rw [rmaxOf] at hrpos; omega
      · exact h
    obtain ⟨x, hxo, hρ, hball, -⟩ := hbp bl hbl
    apply hNL
    refine Flag.alive_lonely v hv hs hF 1 (by norm_num) x (hint x hxo) _ _ hρ hball ?_
    have hc : (37 : ℝ) * T.D * 2 ^ 60 ≤ 4 * bl.r * bl.r * N * 9 := by
      rw [← hblr, ← P60_real]; exact_mod_cast hcon
    rw [show (5 : ℕ) - 1 = 4 from rfl, Finset.sum_Ico_succ_top (by norm_num), Finset.sum_Ico_succ_top (by norm_num),
      Finset.sum_Ico_succ_top (by norm_num), Finset.Ico_self, Finset.sum_empty, zero_add]
    have e4 : 1 / (4 * Flag.mm hs 1) + 1 / (3 * Flag.mm hs 1) + 4 / (9 * Flag.mm hs 1) ≤
        ((bl.r : ℝ) / 2 ^ 30) ^ 2 := by
      rw [hm1, div_pow]
      rw [show (1 : ℝ) / (4 * (N / T.D)) + 1 / (3 * (N / T.D)) + 4 / (9 * (N / T.D)) = 37 * T.D / (36 * N) by
        field_simp; ring]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    linarith
  · intro bl hbl
    by_contra hcon
    push_neg at hcon
    obtain ⟨x, hxo, hρ, hball, hsx⟩ := hbp bl hbl
    apply hNL
    refine Flag.alive_lonely_S v hv hs hF 1 (by norm_num) x (hint x hxo) _ _ hρ hball ?_
    set Tt := VN 4 bl.t ⬝ᵥ c
    set u := (dist Tt P40 + 1023) / 1024
    have hd0 : 0 ≤ dist Tt P40 := (two_dist_le Tt P40 (by norm_num [P40])).1
    have hdu : dist Tt P40 ≤ 1024 * u := by simp only [u]; omega
    have hdz : Flag.dZ ⟪Flag.emb (hs 1), x⟫ = (dist Tt P40 : ℝ) / 2 ^ 40 := by
      rw [hsx, show ((2 : ℝ) ^ 40) = ((2 ^ 40 : ℕ) : ℝ) by norm_num, Flag.dZ_intdiv _ _ (by norm_num)]
      norm_num [P40]
      rfl
    have hdz2 : Flag.dZ ⟪Flag.emb (hs 1), x⟫ ^ 2 ≤ ((u : ℝ) / 2 ^ 30) ^ 2 := by
      rw [hdz]
      apply pow_le_pow_left₀ (by positivity)
      have : (dist Tt P40 : ℝ) ≤ 1024 * u := by exact_mod_cast hdu
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
    have hc0 : ((T.D * P60 * 7 : ℤ) : ℝ) ≤ (((bl.r * bl.r * N - u * u * T.D) * 9 : ℤ) : ℝ) := by
      exact_mod_cast hcon
    have hc : (T.D : ℝ) * 2 ^ 60 * 7 ≤ (bl.r * bl.r * N - u * u * T.D) * 9 := by
      push_cast at hc0; rw [P60_real] at hc0; linarith
    rw [show (5 : ℕ) - 1 = 4 from rfl, show (1 : ℕ) + 1 = 2 from rfl, Finset.sum_Ico_succ_top (by norm_num),
      Finset.sum_Ico_succ_top (by norm_num), Finset.Ico_self, Finset.sum_empty, zero_add]
    have e5 : Flag.dZ ⟪Flag.emb (hs 1), x⟫ ^ 2 / Flag.mm hs 1 ≤ ((u : ℝ) / 2 ^ 30) ^ 2 / Flag.mm hs 1 :=
      div_le_div_of_nonneg_right hdz2 hmpos.le
    have e4 : ((u : ℝ) / 2 ^ 30) ^ 2 / Flag.mm hs 1 + 1 / (3 * Flag.mm hs 1) + 4 / (9 * Flag.mm hs 1) ≤
        ((bl.r : ℝ) / 2 ^ 30) ^ 2 := by
      rw [hm1, div_pow, div_pow]
      rw [show ((u : ℝ) ^ 2 / (2 ^ 30) ^ 2) / (N / T.D) + 1 / (3 * (N / T.D)) + 4 / (9 * (N / T.D)) =
        (9 * u ^ 2 * T.D + 7 * 2 ^ 60 * T.D) / (9 * 2 ^ 60 * N) by field_simp; ring]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    linarith

/-- Cauchy–Schwarz for the class: `c_i² D ≤ G_ii N`. -/
theorem node_cs (T : TNode) (hN : NodeFacts T) (v : Fin 5 → ℤ) (hs : ℕ → Fin 5 → ℤ)
    (hF : Flag.IsFlag v hs) (h0 : hs 0 = VN 5 T.h1) (i : Fin 4) :
    (Bz T *ᵥ hs 1) i * (Bz T *ᵥ hs 1) i * T.D ≤
      (Bz T * (Bz T)ᵀ) i i * ((Bz T *ᵥ hs 1) ⬝ᵥ (Am T *ᵥ (Bz T *ᵥ hs 1))) := by
  have hspan := node_span T hN v hs hF h0
  set a := Flag.tl (Rr (Bz T) i)
  have ha : a ∈ (Flag.Lsp hs 1)ᗮ := by rw [← hspan]; exact Submodule.subset_span ⟨i, rfl⟩
  set p := Flag.proj hs 1 (Flag.emb (hs 1))
  have hci : ((Bz T *ᵥ hs 1) i : ℝ) = ⟪a, p⟫ := by
    rw [← inner_row]
    have h := Submodule.inner_right_of_mem_orthogonal (Flag.sub_proj_mem hs 1 (Flag.emb (hs 1))) ha
    rw [inner_sub_left] at h
    show ⟪a, Flag.emb (hs 1)⟫ = ⟪a, p⟫
    linarith [real_inner_comm a (Flag.emb (hs 1)), real_inner_comm a p]
  have hp : ‖p‖ ^ 2 = Flag.mm hs 1 := rfl
  have hm1 := node_mm1 T hN v hs hF h0
  have haa : ‖a‖ ^ 2 = ((Bz T * (Bz T)ᵀ) i i : ℝ) := by
    rw [Flag.norm_sq_tl]; simp [dotProduct, mul_apply, transpose_apply, Rr]
  have hcs : ⟪a, p⟫ ^ 2 ≤ ‖a‖ ^ 2 * ‖p‖ ^ 2 := by
    have := abs_real_inner_le_norm a p
    rw [← mul_pow, ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) this 2
  rw [← hci, haa, hp, hm1] at hcs
  have hDr : (0 : ℝ) < T.D := by exact_mod_cast hN.Dpos
  have : ((Bz T *ᵥ hs 1) i : ℝ) ^ 2 * T.D ≤ ((Bz T * (Bz T)ᵀ) i i : ℝ) *
      (((Bz T *ᵥ hs 1) ⬝ᵥ (Am T *ᵥ (Bz T *ᵥ hs 1)) : ℤ) : ℝ) := by
    have := mul_le_mul_of_nonneg_right hcs hDr.le
    rwa [mul_assoc, div_mul_cancel₀ _ hDr.ne'] at this
  have h2 : (((Bz T *ᵥ hs 1) i * (Bz T *ᵥ hs 1) i * T.D : ℤ) : ℝ) ≤
      (((Bz T * (Bz T)ᵀ) i i * ((Bz T *ᵥ hs 1) ⬝ᵥ (Am T *ᵥ (Bz T *ᵥ hs 1))) : ℤ) : ℝ) := by
    push_cast; nlinarith
  exact_mod_cast h2

theorem node_box (T : TNode) (hT : nodeCore T = true) (v : Fin 5 → ℤ) (hv : v ≠ 0) (hs : ℕ → Fin 5 → ℤ)
    (hF : Flag.IsFlag v hs) (h0 : hs 0 = VN 5 T.h1)
    (hNL : ¬ ∃ t : ℝ, ∀ j, (1 : ℝ) / 5 ≤ Flag.dZ ((v j : ℝ) * t)) (i : Fin 4) :
    |(Bz T *ᵥ hs 1) i| ≤ (T.box.getD i 0 : ℤ) := by
  have hN := node_facts T hT
  obtain ⟨-, hrpos, hbox⟩ := node_core_balls T hT
  have hell := (node_balls T hT v hv hs hF h0 hNL).1
  have hcs := node_cs T hN v hs hF h0 i
  simp only [box1OK, Bool.and_eq_true, List.all_eq_true, List.mem_range, forceI_eq, decide_eq_true_eq] at hbox
  have hb := hbox.2 i i.2
  have hG : ((gram T.b).getD i []).getD i 0 = (Bz T * (Bz T)ᵀ) i i := by
    rw [← gram_toM T.b hN.lb hN.lr]; rfl
  rw [hG] at hb
  set c := (Bz T *ᵥ hs 1) i
  set N := (Bz T *ᵥ hs 1) ⬝ᵥ (Am T *ᵥ (Bz T *ᵥ hs 1))
  set g := (Bz T * (Bz T)ᵀ) i i
  set r := rmaxOf T.balls
  set B1 : ℤ := (T.box.getD i 0 : ℤ) + 1
  have hD := hN.Dpos
  have hg0 : 0 ≤ g := by
    simp only [g, mul_apply, transpose_apply]; exact Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  have hP : (0 : ℤ) < P60 := by norm_num [P60]
  -- c² D 36 r² ≤ g N 36 r² < g 37 D P60 < B1² 36 r² D
  have h1 : c * c * T.D * (36 * r * r) ≤ g * N * (36 * r * r) :=
    mul_le_mul_of_nonneg_right hcs (by positivity)
  have h2 : g * (36 * r * r * N) ≤ g * (37 * T.D * P60) := mul_le_mul_of_nonneg_left (by linarith) hg0
  have h3 : 37 * g * P60 * T.D < B1 * B1 * 4 * r * r * 9 * T.D := mul_lt_mul_of_pos_right hb hD
  have h4 : c * c < B1 * B1 := by
    by_contra hc; push_neg at hc
    have : B1 * B1 * (36 * r * r * T.D) ≤ c * c * (36 * r * r * T.D) :=
      mul_le_mul_of_nonneg_right hc (by positivity)
    nlinarith
  have hB1 : 0 < B1 := by simp only [B1]; omega
  have := abs_lt_of_sq_lt_sq' (by nlinarith : c ^ 2 < B1 ^ 2) hB1.le
  rw [abs_le]; constructor <;> omega

/-! ## Part 6: the class as a list; `keep1` -/

def L4 (c : Fin 4 → ℤ) : List Int := [c 0, c 1, c 2, c 3]

theorem VN_L4 (c : Fin 4 → ℤ) : VN 4 (L4 c) = c := by
  funext i; fin_cases i <;> rfl

theorem mem_rangeZ (B : ℕ) (x : ℤ) (h : |x| ≤ B) : x ∈ rangeZ B := by
  rw [abs_le] at h
  simp only [rangeZ, List.mem_map, List.mem_range]
  exact ⟨(x + B).toNat, by omega, by omega⟩

theorem mem_boxPts : ∀ (Bs : List ℕ) (l : List Int), l.length = Bs.length →
    (∀ i : ℕ, i < l.length → |l.getD i 0| ≤ (Bs.getD i 0 : ℤ)) → l ∈ boxPts Bs
  | [], l, hl, _ => by simp at hl; simp [boxPts, hl]
  | B :: Bs, [], hl, _ => by simp at hl
  | B :: Bs, x :: xs, hl, h => by
    simp only [boxPts, List.mem_flatMap, List.mem_map]
    refine ⟨x, mem_rangeZ B x (by simpa using h 0 (by simp)), xs, mem_boxPts Bs xs (by simpa using hl)
      (fun i hi => by simpa using h (i + 1) (by simp; omega)), rfl⟩

theorem gcd_dvd_L4 (c : Fin 4 → ℤ) (i : Fin 4) : (gcdL (L4 c) : ℤ) ∣ c i := by
  have h : gcdL (L4 c) = Nat.gcd (Nat.gcd (Nat.gcd (c 0).natAbs (c 1).natAbs) (c 2).natAbs) (c 3).natAbs := by
    simp [gcdL, L4]
  rw [h, Int.natCast_dvd]
  fin_cases i
  · exact (Nat.gcd_dvd_left _ _).trans ((Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _))
  · exact (Nat.gcd_dvd_left _ _).trans ((Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right _ _))
  · exact (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right _ _)
  · exact Nat.gcd_dvd_right _ _

theorem keep1_of_flag (T : TNode) (hT : nodeCore T = true) (v : Fin 5 → ℤ) (hv : v ≠ 0) (hs : ℕ → Fin 5 → ℤ)
    (hF : Flag.IsFlag v hs) (h0 : hs 0 = VN 5 T.h1)
    (hNL : ¬ ∃ t : ℝ, ∀ j, (1 : ℝ) / 5 ≤ Flag.dZ ((v j : ℝ) * t))
    (hn : normalized (L4 (Bz T *ᵥ hs 1)) = true) :
    keep1 T (rmaxOf T.balls) (matVec T.adj (matVec T.b T.e)) (L4 (Bz T *ᵥ hs 1)) = true ∧
      L4 (Bz T *ᵥ hs 1) ∈ boxPts T.box := by
  have hN := node_facts T hT
  set c := Bz T *ᵥ hs 1
  have hNq : quadL T.adj (L4 c) = c ⬝ᵥ (Am T *ᵥ c) := by
    rw [quadL_eq (m := 4) T.adj hN.la hN.lar _ rfl, VN_L4]
  have hab : dot (L4 c) (matVec T.adj (matVec T.b T.e)) = c ⬝ᵥ (Am T *ᵥ (Bz T *ᵥ VN 5 T.e)) := by
    rw [dot_VN (n := 4) _ _ (by simp [matVec, hN.la]), VN_L4, ← mulVec_toM (k := 4) T.adj hN.la _ (by simp [matVec, hN.lb]),
      mulVec_toM T.b hN.lb T.e hN.le]
  obtain ⟨hballs, -, -⟩ := node_core_balls T hT
  obtain ⟨hell, hS⟩ := node_balls T hT v hv hs hF h0 hNL
  have hrp := node_rplus T hN v hs hF h0
  have hg : gcdL (L4 c) = 1 := by
    set g := gcdL (L4 c)
    have hw : c = (g : ℤ) • fun i => c i / g := by
      funext i; simp only [Pi.smul_apply, smul_eq_mul]; exact (Int.mul_ediv_cancel' (gcd_dvd_L4 c i)).symm
    have := node_prim T hN v hs hF h0 g _ hw
    have := Int.eq_one_of_dvd_one (by positivity) this
    exact_mod_cast this
  refine ⟨?_, ?_⟩
  · simp only [keep1, hn, hg, hNq, forceI_eq, Bool.true_and, beq_self_eq_true, Bool.and_eq_true, inEll1, oldR,
      rplus, decide_eq_true_eq, hab, List.all_eq_true, sSurv1]
    refine ⟨⟨⟨hell, ?_⟩, ?_⟩, fun bl hbl => ?_⟩
    · obtain ⟨d0, d1⟩ := two_dist_le (c ⬝ᵥ (Am T *ᵥ (Bz T *ᵥ VN 5 T.e))) T.D hN.Dpos
      nlinarith
    · linarith
    · have hl : bl.t.length = 4 := by
        have := hballs bl hbl
        simp only [ballOK, Bool.and_eq_true, beq_iff_eq] at this
        rw [this.1.1.2, hN.lb]
      rw [dot_comm, dot_VN (n := 4) _ _ rfl, VN_L4]
      exact hS bl hbl
  · refine mem_boxPts T.box _ ?_ fun i hi => ?_
    · have := (node_core_balls T hT).2.2
      simp only [box1OK, Bool.and_eq_true, beq_iff_eq] at this
      rw [this.1]; rfl
    · have hi4 : i < 4 := by simpa [L4] using hi
      have := node_box T hT v hv hs hF h0 hNL ⟨i, hi4⟩
      have e : (L4 c).getD i 0 = c ⟨i, hi4⟩ := by
        rw [← VN_L4 c]; rfl
      rw [e]; exact this

/-! ## Part 7: from a surviving class to a listed child -/

theorem child_of_keep (T : TNode) (hS : survOK T = true) (cl : List Int) (hbox : cl ∈ boxPts T.box)
    (hk : keep1 T (rmaxOf T.balls) (matVec T.adj (matVec T.b T.e)) cl = true) :
    ∃ ch ∈ T.children, ch.c = cl := by
  simp only [survOK, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hS
  obtain ⟨hlen, hz⟩ := hS
  cases hB : T.box with
  | nil => rw [hB] at hbox; simp [boxPts] at hbox; subst hbox; simp [keep1, normalized] at hk
  | cons B0 Bs =>
    rw [hB] at hbox
    simp only [boxPts, List.mem_flatMap, List.mem_map] at hbox
    obtain ⟨x, hx, w, hw, rfl⟩ := hbox
    obtain ⟨k, hkl, hkx⟩ := List.mem_iff_getElem.1 hx
    rw [hB] at hlen
    simp only [List.headD_cons] at hlen
    have hkg : k < T.groups.length := by omega
    have hmem : (x, T.groups[k]) ∈ (rangeZ (T.box.headD 0)).zip T.groups := by
      rw [hB, List.headD_cons, List.mem_iff_getElem]
      refine ⟨k, by simp [hlen, hkl], ?_⟩
      simp [hkx]
    have hsl := hz _ hmem
    simp only [sliceOK, forceI_eq, beq_iff_eq] at hsl
    have hin : x :: w ∈ survSlice T (rmaxOf T.balls) (matVec T.adj (matVec T.b T.e)) x := by
      simp only [survSlice, List.mem_filter, List.mem_map, hB, List.tail_cons]
      exact ⟨⟨w, hw, rfl⟩, hk⟩
    rw [hsl] at hin
    obtain ⟨ch, hch, hc⟩ := List.mem_map.1 hin
    exact ⟨ch, List.mem_flatten.2 ⟨_, List.getElem_mem hkg, hch⟩, hc⟩

/-! ## Part 8: the listed `h₂` differs from the flag's by a multiple of `h₁` -/

theorem emb_inj (x y : Fin 5 → ℤ) (h : Flag.emb x = Flag.emb y) : x = y := by
  funext i
  have := congrArg (fun p : Flag.E 5 => p i) h
  simpa [Flag.emb] using this

theorem h2_shift (T : TNode) (hN : NodeFacts T) (v : Fin 5 → ℤ) (hs : ℕ → Fin 5 → ℤ)
    (hF : Flag.IsFlag v hs) (h0 : hs 0 = VN 5 T.h1) (h2 : Fin 5 → ℤ) (he : Bz T *ᵥ h2 = Bz T *ᵥ hs 1) :
    ∃ z : ℤ, hs 1 = h2 + z • hs 0 := by
  set y := hs 1 - h2
  have hy : Bz T *ᵥ y = 0 := by simp only [y, mulVec_sub, he, sub_self]
  have hL := Flag.ker_of_span hs 0 (Bz T) (node_span T hN v hs hF h0) y hy
  rw [Flag.Lsp_succ, Flag.Lsp_zero, sup_bot_eq, Submodule.mem_span_singleton] at hL
  obtain ⟨q, hq⟩ := hL
  set z : ℤ := ∑ i, VN 5 T.e i * y i
  have hz : q = z := by
    have h1 := congrArg (fun p => ⟪Flag.emb (VN 5 T.e), p⟫) hq
    simp only [inner_smul_right, Flag.inner_emb] at h1
    have h2' : (∑ i, VN 5 T.e i * hs 0 i : ℤ) = 1 := by rw [h0]; exact hN.eh
    rw [h2', Int.cast_one, mul_one] at h1
    exact h1
  refine ⟨z, ?_⟩
  have : y = z • hs 0 := emb_inj _ _ (by rw [← hq, hz, Flag.emb_smul])
  rw [← this]; simp [y]

/-! ## Part 9: the witness as a signed permutation -/

theorem permOK_facts (perm : List Nat) (sg : List Int) (h : permOK perm sg = true) :
    perm.length = 5 ∧ (∀ x ∈ perm, x < 5) ∧ perm.Nodup ∧ sg.length = 5 ∧ ∀ x ∈ sg, x * x = 1 := by
  simp only [permOK, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

def permFun (perm : List Nat) (h5 : perm.length = 5) (hlt : ∀ x ∈ perm, x < 5) (i : Fin 5) : Fin 5 :=
  ⟨perm[(i : ℕ)]'(by omega), hlt _ (List.getElem_mem _)⟩

theorem permFun_inj (perm : List Nat) (h5 : perm.length = 5) (hlt : ∀ x ∈ perm, x < 5) (hnd : perm.Nodup) :
    Function.Injective (permFun perm h5 hlt) := by
  intro i j hij
  simp only [permFun, Fin.mk.injEq] at hij
  exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).1 hij)

noncomputable def spOf (perm : List Nat) (sg : List Int) (h : permOK perm sg = true) : Flag.SP 5 :=
  have hf := permOK_facts perm sg h
  { σ := Equiv.ofBijective _ (Finite.injective_iff_bijective.1 (permFun_inj perm hf.1 hf.2.1 hf.2.2.1))
    s := fun i => sg.getD i 0
    hs := fun i => by
      have hi : (i : ℕ) < sg.length := by rw [hf.2.2.2.1]; exact i.2
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
      exact hf.2.2.2.2 _ (List.getElem_mem hi) }

theorem spOf_act (perm : List Nat) (sg : List Int) (h : permOK perm sg = true) (x : List Int) :
    (spOf perm sg h).act (VN 5 x) = VN 5 (act perm sg x) := by
  have hf := permOK_facts perm sg h
  funext i
  simp only [Flag.SP.act, spOf, Equiv.ofBijective_apply, permFun, VN, act]
  have hp : (i : ℕ) < perm.length := by omega
  simp [List.getD_eq_getElem?_getD, i.2, List.getElem?_eq_getElem hp]

theorem VN_lin (eps a : ℤ) (r1 r2 : List Int) :
    VN 5 ((List.range 5).map fun i => eps * r2.getD i 0 + a * r1.getD i 0) = eps • VN 5 r2 + a • VN 5 r1 := by
  funext i
  simp only [VN, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range i.2, Option.map_some, Option.getD_some]

/-! ## Part 10: from a flag through a depth-1 node to a listed representative -/

theorem normalized_or_neg (c : Fin 4 → ℤ) (hc : c ≠ 0) :
    normalized (L4 c) = true ∨ normalized (L4 ((-1 : ℤ) • c)) = true := by
  have h : ¬ (c 0 = 0 ∧ c 1 = 0 ∧ c 2 = 0 ∧ c 3 = 0) := by
    rintro ⟨h0, h1, h2, h3⟩; apply hc; funext i; fin_cases i <;> assumption
  simp only [L4, normalized, Pi.smul_apply, smul_eq_mul, neg_one_mul, neg_eq_zero, Left.neg_pos_iff]
  by_cases h0 : c 0 = 0 <;> by_cases h1 : c 1 = 0 <;> by_cases h2 : c 2 = 0 <;> by_cases h3 : c 3 = 0 <;>
    simp [h0, h1, h2, h3] at h ⊢ <;> omega

theorem rechoose_eval (hs : ℕ → Fin 5 → ℤ) (s a : ℤ) :
    (fun i => if i = 1 then s • hs 1 + a • hs 0 else hs i) 0 = hs 0 ∧
    (fun i => if i = 1 then s • hs 1 + a • hs 0 else hs i) 1 = s • hs 1 + a • hs 0 := by simp

theorem node_rep (repH : List (List Int × List Int)) (T : TNode) (hT : nodeOK repH T = true)
    (v : Fin 5 → ℤ) (hv : v ≠ 0) (hs : ℕ → Fin 5 → ℤ) (hF : Flag.IsFlag v hs) (h0 : hs 0 = VN 5 T.h1)
    (hNL : ¬ ∃ t : ℝ, ∀ j, (1 : ℝ) / 5 ≤ Flag.dZ ((v j : ℝ) * t)) :
    ∃ p ∈ repH, ∃ g : Flag.SP 5, ∃ hs' : ℕ → Fin 5 → ℤ, Flag.IsFlag (g.act v) hs' ∧
      hs' 0 = VN 5 p.1 ∧ hs' 1 = VN 5 p.2 := by
  simp only [nodeOK, Bool.and_eq_true, List.all_eq_true] at hT
  obtain ⟨⟨hC, hS⟩, hK⟩ := hT
  have hN := node_facts T hC
  -- the class is nonzero
  have hc0 : Bz T *ᵥ hs 1 ≠ 0 := by
    intro h
    have hL := Flag.ker_of_span hs 0 (Bz T) (node_span T hN v hs hF h0) (hs 1) h
    apply Flag.proj_ne_zero v hs hF 1 (by norm_num)
    simp only [Flag.proj]
    rw [Submodule.starProjection_apply_eq_zero_iff, Submodule.orthogonal_orthogonal]; exact hL
  -- normalise the sign of h₂
  obtain ⟨ε, hε, hnorm⟩ : ∃ ε : ℤ, ε * ε = 1 ∧ normalized (L4 (ε • (Bz T *ᵥ hs 1))) = true := by
    rcases normalized_or_neg _ hc0 with h | h
    · exact ⟨1, rfl, by simpa using h⟩
    · exact ⟨-1, rfl, h⟩
  set hsE : ℕ → Fin 5 → ℤ := fun i => if i = 1 then ε • hs 1 + (0 : ℤ) • hs 0 else hs i
  have hFE : Flag.IsFlag v hsE := Flag.flag_rechoose v hs hF (by norm_num) ε 0 hε
  obtain ⟨hE0, hE1⟩ := rechoose_eval hs ε 0
  have hE0' : hsE 0 = VN 5 T.h1 := hE0.trans h0
  have hcE : Bz T *ᵥ hsE 1 = ε • (Bz T *ᵥ hs 1) := by
    funext i; simp [hsE, mulVec, dotProduct, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
  rw [← hcE] at hnorm
  obtain ⟨hk, hbox⟩ := keep1_of_flag T hC v hv hsE hFE hE0' hNL hnorm
  obtain ⟨ch, hch, hcc⟩ := child_of_keep T hS _ hbox hk
  have hok := hK ch hch
  simp only [childOK1, Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨hl2, hmv⟩, hperm⟩, heps⟩, hwit⟩ := hok
  cases hr : repH[ch.ri]? with
  | none => rw [hr] at hwit; simp at hwit
  | some p =>
    rw [hr] at hwit
    simp only [Bool.and_eq_true, beq_iff_eq] at hwit
    obtain ⟨hw1, hw2⟩ := hwit
    have hpmem : p ∈ repH := List.mem_of_getElem? hr
    -- the listed h₂
    have hB2 : Bz T *ᵥ VN 5 ch.h2 = Bz T *ᵥ hsE 1 := by
      rw [mulVec_toM T.b hN.lb ch.h2 hl2, hmv, hcc, VN_L4]
    obtain ⟨z, hz⟩ := h2_shift T hN v hsE hFE hE0' (VN 5 ch.h2) hB2
    set g := spOf ch.perm ch.sg hperm
    have hFG := Flag.flag_act g v hsE hFE
    have hG0 : g.act (hsE 0) = VN 5 p.1 := by rw [hE0', spOf_act, hw1]
    have hG1 : g.act (hsE 1) = ch.eps • VN 5 p.2 + (ch.a + z) • VN 5 p.1 := by
      rw [hz, Flag.SP.act_add, Flag.SP.act_smul, spOf_act, hw2, VN_lin, hG0, add_smul]; abel
    set hsG : ℕ → Fin 5 → ℤ := fun i => g.act (hsE i)
    have hFR := Flag.flag_rechoose (g.act v) hsG hFG (by norm_num) ch.eps (-(ch.eps * (ch.a + z))) heps
    obtain ⟨hR0, hR1⟩ := rechoose_eval hsG ch.eps (-(ch.eps * (ch.a + z)))
    refine ⟨p, hpmem, g, _, hFR, ?_, ?_⟩
    · simp only [if_neg (show (0 : ℕ) ≠ 1 by norm_num)]; exact hG0
    · simp only [if_pos rfl]
      show ch.eps • g.act (hsE 1) + -(ch.eps * (ch.a + z)) • g.act (hsE 0) = VN 5 p.2
      rw [hG1, hG0, smul_add, smul_smul, smul_smul, heps, one_smul, neg_smul, mul_smul]
      abel

/-! ## Part 11: the root -/

theorem dZ_le_half (a : ℝ) : Flag.dZ a ≤ 1 / 2 := by
  unfold Flag.dZ
  rcases le_total (Int.fract a) (1 / 2) with h | h
  · exact (min_le_left _ _).trans h
  · exact (min_le_right _ _).trans (by linarith)

theorem dZ_nonneg (a : ℝ) : 0 ≤ Flag.dZ a := by
  unfold Flag.dZ
  exact le_min (Int.fract_nonneg a) (by linarith [Int.fract_lt_one a])

/-- root clauses: with `N = |h₁|²` and `u` as in `rootS`, `243 N P60 < 2700 u² + 3700 P60` and `729 N < 13125`. -/
theorem root_bounds (v : Fin 5 → ℤ) (hv : v ≠ 0) (hs : ℕ → Fin 5 → ℤ) (hF : Flag.IsFlag v hs)
    (hNL : ¬ ∃ t : ℝ, ∀ j, (1 : ℝ) / 5 ≤ Flag.dZ ((v j : ℝ) * t)) :
    let N : ℤ := ∑ i, hs 0 i * hs 0 i
    let u : ℤ := (dist (∑ i, hs 0 i * (P40 / 2)) P40 + 1023) / 1024
    (9 * N * P60 - 100 * u * u) * 27 < 100 * P60 * 37 ∧ 729 * N < 13125 := by
  intro N u
  set x : Flag.E 5 := WithLp.toLp 2 (fun _ => (1 / 2 : ℝ))
  have hL0 : Flag.Lsp hs 0 = ⊥ := Flag.Lsp_zero hs
  have hm0 : Flag.mm hs 0 = (N : ℝ) := by
    rw [Flag.mm, Flag.proj, Submodule.starProjection_eq_self_iff.2 (by rw [hL0, Submodule.bot_orthogonal_eq_top]; trivial)]
    rw [← real_inner_self_eq_norm_sq, Flag.inner_emb]
  have hmpos := Flag.mm_pos v hs hF 0 (by norm_num)
  have hk0 := Flag.kz_step v hs hF 0 (by norm_num)
  have hk1 := Flag.kz_step v hs hF 1 (by norm_num)
  have hk2 := Flag.kz_step v hs hF 2 (by norm_num)
  have hm1 := Flag.mm_pos v hs hF 1 (by norm_num)
  have hm2 := Flag.mm_pos v hs hF 2 (by norm_num)
  have hm3 := Flag.mm_pos v hs hF 3 (by norm_num)
  have hsum3 : 1 / (4 * Flag.mm hs 1) + 1 / (4 * Flag.mm hs 2) + 1 / (4 * Flag.mm hs 3) ≤
      37 / (27 * Flag.mm hs 0) := by
    have a1 : 1 / (4 * Flag.mm hs 1) ≤ 1 / (3 * Flag.mm hs 0) := by
      apply one_div_le_one_div_of_le (by positivity); linarith
    have a2 : 1 / (4 * Flag.mm hs 2) ≤ 4 / (9 * Flag.mm hs 0) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
    have a3 : 1 / (4 * Flag.mm hs 3) ≤ 16 / (27 * Flag.mm hs 0) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
    have : 1 / (3 * Flag.mm hs 0) + 4 / (9 * Flag.mm hs 0) + 16 / (27 * Flag.mm hs 0) = 37 / (27 * Flag.mm hs 0) := by
      field_simp; ring
    linarith
  -- the alive test fails
  have hball : ∀ j : Fin 5, (3 / 10 : ℝ) * ‖(Flag.Lsp hs 0)ᗮ.starProjection (EuclideanSpace.single j (1 : ℝ))‖ ≤
      Flag.dZ (x j) - 1 / 5 := by
    intro j
    rw [Submodule.starProjection_eq_self_iff.2 (by rw [hL0, Submodule.bot_orthogonal_eq_top]; trivial)]
    simp only [EuclideanSpace.norm_single, norm_one, x]
    have : Flag.dZ (1 / 2) = 1 / 2 := by
      unfold Flag.dZ
      rw [show (1 / 2 : ℝ) = ((1 : ℤ) : ℝ) / ((2 : ℕ) : ℝ) by norm_num, Int.fract_div_intCast_eq_div_intCast_mod]
      norm_num
    show 3 / 10 * 1 ≤ Flag.dZ (1 / 2) - 1 / 5
    rw [this]; norm_num
  have hS : ¬ (Flag.dZ ⟪Flag.emb (hs 0), x⟫ ^ 2 / Flag.mm hs 0 +
      ∑ i ∈ Finset.Ico (0 + 1) (5 - 1), 1 / (4 * Flag.mm hs i) ≤ (3 / 10 : ℝ) ^ 2) := fun h =>
    hNL (Flag.alive_lonely_S v hv hs hF 0 (by norm_num) x (fun i hi => absurd hi (by omega)) _ _ (by norm_num)
      hball h)
  rw [show (0 : ℕ) + 1 = 1 from rfl, show (5 : ℕ) - 1 = 4 from rfl, Finset.sum_Ico_succ_top (by norm_num),
    Finset.sum_Ico_succ_top (by norm_num), Finset.sum_Ico_succ_top (by norm_num), Finset.Ico_self,
    Finset.sum_empty, zero_add] at hS
  push_neg at hS
  set d := Flag.dZ ⟪Flag.emb (hs 0), x⟫
  have hd0 := dZ_nonneg ⟪Flag.emb (hs 0), x⟫
  have hd1 := dZ_le_half ⟪Flag.emb (hs 0), x⟫
  have hN : (0 : ℝ) < N := hm0 ▸ hmpos
  -- 243 N < 2700 d² + 3700
  have key : 243 * (N : ℝ) < 2700 * d ^ 2 + 3700 := by
    have h1 : (3 / 10 : ℝ) ^ 2 < d ^ 2 / N + 37 / (27 * N) := by rw [← hm0]; linarith
    have h2 : d ^ 2 / N + 37 / (27 * N) = (27 * d ^ 2 + 37) / (27 * N) := by field_simp
    rw [h2, lt_div_iff₀ (by positivity)] at h1
    nlinarith
  -- d = dist / 2^40
  set Tt : ℤ := ∑ i, hs 0 i * (P40 / 2)
  have hdx : d = (dist Tt P40 : ℝ) / 2 ^ 40 := by
    have e : ⟪Flag.emb (hs 0), x⟫ = (Tt : ℝ) / ((2 ^ 40 : ℕ) : ℝ) := by
      rw [Flag.inner_emb_apply]
      simp only [x, Tt, P40]
      push_cast
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun i _ => by ring
    simp only [d]
    rw [e, Flag.dZ_intdiv _ _ (by norm_num)]
    norm_num [P40]
  have hd0' : 0 ≤ dist Tt P40 := (two_dist_le Tt P40 (by norm_num [P40])).1
  have hdu : dist Tt P40 ≤ 1024 * u := by simp only [u, Tt]; omega
  have hdu' : d ≤ (u : ℝ) / 2 ^ 30 := by
    rw [hdx, div_le_div_iff₀ (by positivity) (by positivity)]
    have : (dist Tt P40 : ℝ) ≤ 1024 * u := by exact_mod_cast hdu
    nlinarith
  constructor
  · have h3 : 243 * (N : ℝ) * 2 ^ 60 < 2700 * (u : ℝ) ^ 2 + 3700 * 2 ^ 60 := by
      have : d ^ 2 ≤ ((u : ℝ) / 2 ^ 30) ^ 2 := pow_le_pow_left₀ hd0 hdu' 2
      rw [div_pow] at this
      have h4 : d ^ 2 * 2 ^ 60 ≤ (u : ℝ) ^ 2 := by
        rw [le_div_iff₀ (by positivity)] at this; nlinarith
      nlinarith
    have : (((9 * N * P60 - 100 * u * u) * 27 : ℤ) : ℝ) < ((100 * P60 * 37 : ℤ) : ℝ) := by
      push_cast; rw [P60_real]; nlinarith
    exact_mod_cast this
  · have : (729 * N : ℝ) < 13125 := by nlinarith
    exact_mod_cast this

/-! ## Part 12: sorting `h₁`, the candidate list, the fates -/

theorem exists_sort (h : Fin 5 → ℤ) : ∃ g : Flag.SP 5, (∀ i, 0 ≤ g.act h i) ∧
    ∀ k k' : Fin 5, (k' : ℕ) = k + 1 → g.act h k' ≤ g.act h k := by
  obtain ⟨π, -, hπ⟩ := Gen5.Sort.exists_sorting_perm (m := 5) id (fun _ _ h => h) h
  refine ⟨⟨π, fun i => if h (π i) < 0 then -1 else 1, fun i => by dsimp only; split_ifs <;> norm_num⟩, ?_, ?_⟩
  · intro i; simp only [Flag.SP.act]; split_ifs with hh <;> linarith
  · intro k k' hk
    have e : ∀ i, (⟨π, fun i => if h (π i) < 0 then -1 else 1, fun i => by dsimp only; split_ifs <;> norm_num⟩ : Flag.SP 5).act h i
        = |h (π i)| := by
      intro i; simp only [Flag.SP.act]; split_ifs with hh
      · rw [abs_of_neg hh]; ring
      · rw [abs_of_nonneg (not_lt.1 hh)]; ring
    rw [e, e]; exact hπ k k' hk

def L5 (c : Fin 5 → ℤ) : List Int := [c 0, c 1, c 2, c 3, c 4]

theorem VN_L5 (c : Fin 5 → ℤ) : VN 5 (L5 c) = c := by
  funext i; fin_cases i <;> rfl

theorem prim0 (v : Fin 5 → ℤ) (hs : ℕ → Fin 5 → ℤ) (hF : Flag.IsFlag v hs) (g : ℤ) (w : Fin 5 → ℤ)
    (h : hs 0 = g • w) : g ∣ 1 := by
  have hg : g ≠ 0 := by
    intro hg0
    apply Flag.proj_ne_zero v hs hF 0 (by norm_num)
    have e0 : Flag.emb (0 : Fin 5 → ℤ) = 0 := by ext; simp [Flag.emb]
    rw [h, hg0, zero_smul, e0, Flag.proj, map_zero]
  have hwL : w ∈ Flag.Lrel v := by
    have := hF.mem 0 (by norm_num)
    simp only [Flag.Lrel, Set.mem_setOf_eq, h, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum] at this ⊢
    exact (mul_eq_zero.1 this).resolve_left hg
  obtain ⟨c, hc⟩ := Flag.emb_flag v hs hF w hwL
  set i0 : Fin (5 - 1) := ⟨0, by norm_num⟩
  have e : ∑ i, ((g : ℝ) * c i) • Flag.emb (hs i) = ∑ i, (if i = i0 then (1 : ℝ) else 0) • Flag.emb (hs i) := by
    rw [← Flag.emb_single hs i0, show hs i0 = hs 0 from rfl, h, Flag.emb_smul, hc, Finset.smul_sum]
    simp only [smul_smul]
  have := congrFun (Flag.coef_eq hF.indep _ _ e) i0
  simp at this
  exact ⟨c i0, by exact_mod_cast this.symm⟩

theorem gcd_dvd_L5 (c : Fin 5 → ℤ) (i : Fin 5) : (gcdL (L5 c) : ℤ) ∣ c i := by
  have h : gcdL (L5 c) = Nat.gcd (Nat.gcd (Nat.gcd (Nat.gcd (c 0).natAbs (c 1).natAbs) (c 2).natAbs) (c 3).natAbs)
      (c 4).natAbs := by simp [gcdL, L5]
  rw [h, Int.natCast_dvd]
  fin_cases i
  · exact (Nat.gcd_dvd_left _ _).trans ((Nat.gcd_dvd_left _ _).trans ((Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _)))
  · exact (Nat.gcd_dvd_left _ _).trans ((Nat.gcd_dvd_left _ _).trans ((Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right _ _)))
  · exact (Nat.gcd_dvd_left _ _).trans ((Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right _ _))
  · exact (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right _ _)
  · exact Nat.gcd_dvd_right _ _

theorem rootS_of (h : Fin 5 → ℤ) (hb : (9 * (∑ i, h i * h i) * P60 - 100 *
      ((dist (∑ i, h i * (P40 / 2)) P40 + 1023) / 1024) * ((dist (∑ i, h i * (P40 / 2)) P40 + 1023) / 1024)) * 27
      < 100 * P60 * 37) : rootS (L5 h) = true := by
  simp only [rootS, forceI_eq, decide_eq_true_eq, sqn]
  have e1 : dot (L5 h) (L5 h) = ∑ i, h i * h i := by simp [L5, dot, Fin.sum_univ_five]; ring
  have e2 : dot (L5 h) (List.replicate 5 (P40 / 2)) = ∑ i, h i * (P40 / 2) := by
    simp [L5, dot, Fin.sum_univ_five, List.replicate]; ring
  rw [e1, e2]; exact hb

/-- Main theorem of the top tree. -/
theorem top_sound (repH : List (List Int × List Int)) (fs : List Fate) (hfs : fs.map fateH1 = h1Cands)
    (hok : fs.all (fateOK repH) = true) (v : Fin 5 → ℤ) (hv0 : ∀ i, v i ≠ 0)
    (hvd : ∀ i j, i ≠ j → (v i).natAbs ≠ (v j).natAbs)
    (hNL : ¬ ∃ t : ℝ, ∀ j, (1 : ℝ) / 5 ≤ Flag.dZ ((v j : ℝ) * t)) :
    ∃ p ∈ repH, ∃ g1 g2 : Flag.SP 5, ∃ hs : ℕ → Fin 5 → ℤ, Flag.IsFlag (g2.act (g1.act v)) hs ∧
      hs 0 = VN 5 p.1 ∧ hs 1 = VN 5 p.2 := by
  have hv : v ≠ 0 := fun h => hv0 0 (by rw [h]; rfl)
  obtain ⟨hs0, hF0⟩ := Flag.flag_exists v hv
  obtain ⟨g1, hpos, hdec⟩ := exists_sort (hs0 0)
  set v1 := g1.act v
  set hs := fun i => g1.act (hs0 i)
  have hF : Flag.IsFlag v1 hs := Flag.flag_act g1 v hs0 hF0
  have hv1 : v1 ≠ 0 := by
    intro h; apply hv0 (g1.σ 0)
    have := congrFun h 0
    simp only [v1, Flag.SP.act, Pi.zero_apply, mul_eq_zero] at this
    rcases this with h1 | h1
    · have := g1.hs 0; rw [h1] at this; simp at this
    · exact h1
  have hNL1 : ¬ ∃ t : ℝ, ∀ j, (1 : ℝ) / 5 ≤ Flag.dZ ((v1 j : ℝ) * t) := by
    rw [Flag.lonely_act]; exact hNL
  have hv10 : ∀ i, v1 i ≠ 0 := by
    intro i h
    simp only [v1, Flag.SP.act, mul_eq_zero] at h
    rcases h with h | h
    · have := g1.hs i; rw [h] at this; simp at this
    · exact hv0 _ h
  have hv1d : ∀ i j, i ≠ j → (v1 i).natAbs ≠ (v1 j).natAbs := by
    intro i j hij
    have hsi : ∀ i, (g1.s i).natAbs = 1 := fun i => by
      rcases Int.eq_one_or_neg_one_of_mul_eq_one (g1.hs i) with h | h <;> simp [h]
    simp only [v1, Flag.SP.act, Int.natAbs_mul, hsi, one_mul]
    exact hvd _ _ (fun h => hij (g1.σ.injective h))
  obtain ⟨hS, hB⟩ := root_bounds v1 hv1 hs hF hNL1
  set h1 := hs 0
  set l1 := L5 h1
  have hl1 : VN 5 l1 = h1 := VN_L5 h1
  -- h₁ is in the candidate list
  have hN : 729 * (∑ i, h1 i * h1 i) < 13125 := hB
  have hsq : ∀ i, h1 i * h1 i ≤ ∑ i, h1 i * h1 i := fun i =>
    Finset.single_le_sum (f := fun i => h1 i * h1 i) (fun j _ => mul_self_nonneg _) (Finset.mem_univ i)
  have hle8 : ∀ i, h1 i ≤ 8 := fun i => by nlinarith [hsq i, hpos i]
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
  have p4 : 0 ≤ h1 4 := hpos 4
  have h10 : h1 0 ≠ 0 := by
    intro h0
    have : ∀ i, h1 i = 0 := by
      intro i; fin_cases i <;> first | exact h0 | (show h1 1 = 0; omega) | (show h1 2 = 0; omega) | (show h1 3 = 0; omega) | (show h1 4 = 0; omega)
    apply Flag.proj_ne_zero v1 hs hF 0 (by norm_num)
    have hz : hs 0 = 0 := funext this
    have e0 : Flag.emb (0 : Fin 5 → ℤ) = 0 := by ext; simp [Flag.emb]
    rw [hz, e0, Flag.proj, map_zero]
  have h11 : h1 1 ≠ 0 := by
    intro h1z
    have hz : ∀ i : Fin 5, i ≠ 0 → h1 i = 0 := by
      intro i hi; fin_cases i <;> first | exact absurd rfl hi | (show h1 1 = 0; omega) | (show h1 2 = 0; omega) | (show h1 3 = 0; omega) | (show h1 4 = 0; omega)
    rw [Fin.sum_univ_five, hz 1 (by decide), hz 2 (by decide), hz 3 (by decide), hz 4 (by decide)] at hrel
    simp at hrel
    rcases hrel with h | h
    · exact h10 h
    · exact hv10 0 h
  have hmem : l1 ∈ h1Cands := by
    simp only [h1Cands, List.mem_filter, List.mem_flatMap, List.mem_map, List.mem_range]
    have hr : ∀ i, ∃ a < 9, ((a : ℕ) : ℤ) = h1 i := fun i => ⟨(h1 i).toNat, by have := hle8 i; omega,
      by have : 0 ≤ h1 i := hpos i; omega⟩
    obtain ⟨a0, ha0, e0⟩ := hr 0
    obtain ⟨a1, ha1, e1⟩ := hr 1
    obtain ⟨a2, ha2, e2⟩ := hr 2
    obtain ⟨a3, ha3, e3⟩ := hr 3
    obtain ⟨a4, ha4, e4⟩ := hr 4
    refine ⟨⟨_, ⟨a0, ha0, e0⟩, _, ⟨a1, ha1, e1⟩, _, ⟨a2, ha2, e2⟩, _, ⟨a3, ha3, e3⟩, _, ⟨a4, ha4, e4⟩, rfl⟩, ?_⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
    refine ⟨⟨⟨?_, ?_⟩, hgcd⟩, ?_⟩
    · simp [nonincL, l1, L5]; omega
    · simp only [rootB, decide_eq_true_eq, sqn]
      have : dot l1 l1 = ∑ i, h1 i * h1 i := by simp [l1, L5, dot, Fin.sum_univ_five]; ring
      rw [this]; exact hN
    · have hl : l1 = h1 0 :: h1 1 :: [h1 2, h1 3, h1 4] := rfl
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
    simp [fateOK, hrS] at hfok
  | nadm h =>
    simp only [fateH1] at hfe; subst hfe
    simp only [fateOK, Bool.and_eq_true, beq_iff_eq] at hfok
    have e : h1 = VN 5 [1, 1, 0, 0, 0] := by rw [← hl1, hfok.2]
    rw [e] at hrel
    simp [VN, Fin.sum_univ_five] at hrel
    exfalso
    apply hv1d 0 1 (by decide)
    have : v1 1 = -v1 0 := by linarith
    rw [this, Int.natAbs_neg]
  | node T =>
    simp only [fateH1] at hfe
    simp only [fateOK, Bool.and_eq_true] at hfok
    obtain ⟨p, hp, g2, hs', hF', e0, e1⟩ := node_rep repH T hfok.2 v1 hv1 hs hF (by rw [hfe, hl1]) hNL1
    exact ⟨p, hp, g1, g2, hs', hF', e0, e1⟩

end Gen5.Top
