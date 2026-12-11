import LRSpectrumFull.Sext6.Gen6.LaneB.DeadGen

/-!
# Fable proof seat (2026-12-10): ONE generic interior level of the flag tree

**STATUS: SOURCE ONLY, NOT YET CHECKED BY LEAN.** The seat's 2000 MB ceiling is below the import footprint of the
flag layer (import of `Gen5.Alive` alone: 2.8 GB RSS, watchdog kill, logs `fable_proof/logs/L1.watch`, `P1.watch`).
Check with one process at a ceiling of about 4500 MB: `bash SIX_SPEED_LEAN/fable_proof/runlean.sh L2 <this file> 4500`.
Every proof is a transcription of an existing compiled Gen5 proof (`node_span`, `node_mm1`, `node_rplus`, `kz_rep`,
`node_prim`, `node_balls` part 1) with `0`/`1` replaced by `k`/`k+1`; expect small tactic repairs.

`LFacts hs k d Bz A D Dm e`: integer rows `Bz` (`d × n`) orthogonal to `hs 0 … hs k`, Gram determinant `D`, adjugate `A`,
Bézout vector `e` (`e·hs k = 1`, `e ⟂ hs j` for `j < k`), bordered determinant `Dm`.
From it, for ANY `n`, depth `k` and rank `d`, every clause that `Check6.keepF` tests on the class `c = Bz·hs (k+1)`:
R+, KZ (R), primitivity, ellipsoid (Lemma 14.2), Cauchy–Schwarz for the box, and the descent step to the next level.
The three interior levels of Gen6 (top node `k = 0, d = 5`; rep `k = 1, d = 4`; node `k = 2, d = 3`) and both of Gen5
are instances; only the list ↔ matrix unpacking of `nodeCore` / `repDataOK` / `node3DataOK` is level-specific.
-/

namespace Gen5.Flag

open RealInnerProductSpace Matrix

variable {n : ℕ}

/-! ### KZ tail, any length -/

/-- `Σ_{j<t} (4/3)^j`: `1, 7/3, 37/9, 175/27` for `t = 1, 2, 3, 4` (the ellipsoid constants `C_t`). -/
noncomputable def tailC (t : ℕ) : ℝ := ∑ j ∈ Finset.range t, ((4 : ℝ) / 3) ^ j

theorem mm_geom (v : Fin n → ℤ) (hs : ℕ → Fin n → ℤ) (hF : IsFlag v hs) (a : ℕ) :
    ∀ j, a + j < n - 1 → ((3 : ℝ) / 4) ^ j * mm hs a ≤ mm hs (a + j)
  | 0, _ => by simp
  | j + 1, h => by
    have ih := mm_geom v hs hF a j (by omega)
    have hk := kz_step v hs hF (a + j) (by omega)
    have e : ((3 : ℝ) / 4) ^ (j + 1) * mm hs a = 3 / 4 * ((3 / 4) ^ j * mm hs a) := by ring
    rw [e]
    show _ ≤ mm hs (a + j + 1)
    linarith

/-- **Tail bound of Lemma 14.2 at every depth**: `Σ_{a ≤ i < a+t} 1/(4 m_i) ≤ C_t / (4 m_a)`. -/
theorem tail_geom (v : Fin n → ℤ) (hs : ℕ → Fin n → ℤ) (hF : IsFlag v hs) (a t : ℕ) (hat : a + t ≤ n - 1) :
    ∑ i ∈ Finset.Ico a (a + t), 1 / (4 * mm hs i) ≤ tailC t / (4 * mm hs a) := by
  rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left, tailC, Finset.sum_div]
  refine Finset.sum_le_sum fun j hj => ?_
  have hj' : a + j < n - 1 := by have := Finset.mem_range.1 hj; omega
  have hma := mm_pos v hs hF a (by omega)
  have hg := mm_geom v hs hF a j hj'
  have hmj := mm_pos v hs hF (a + j) hj'
  have hp : (0 : ℝ) < (4 / 3) ^ j := by positivity
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have e : ((4 : ℝ) / 3) ^ j * ((3 / 4) ^ j * mm hs a) = mm hs a := by
    rw [← mul_assoc, ← mul_pow]; norm_num
  have := mul_le_mul_of_nonneg_left hg hp.le
  rw [e] at this
  linarith

/-- tail from the NEXT index, relative to `m_a`: feeds (S) (`sq/s3 = C_{d-2}/3`) and `dead_gen` (`pn/pd = C_{d-2}`). -/
theorem tail_next (v : Fin n → ℤ) (hs : ℕ → Fin n → ℤ) (hF : IsFlag v hs) (a t : ℕ) (ha : a + 1 < n - 1)
    (hat : a + 1 + t ≤ n - 1) :
    ∑ i ∈ Finset.Ico (a + 1) (a + 1 + t), 1 / (4 * mm hs i) ≤ tailC t / (3 * mm hs a) := by
  refine (tail_geom v hs hF (a + 1) t hat).trans ?_
  have hk := kz_step v hs hF a ha
  have hma := mm_pos v hs hF a (by omega)
  have h0 : 0 ≤ tailC t := Finset.sum_nonneg fun j _ => by positivity
  exact div_le_div_of_nonneg_left h0 (by positivity) (by linarith)

/-! ### the level -/

/-- the quadratic form `N = cᵀ A c` of the class `c = Bz·h` -/
abbrev qN {d : ℕ} (Bz : Matrix (Fin d) (Fin n) ℤ) (A : Matrix (Fin d) (Fin d) ℤ) (h : Fin n → ℤ) : ℤ :=
  (Bz *ᵥ h) ⬝ᵥ (A *ᵥ (Bz *ᵥ h))

structure LFacts (hs : ℕ → Fin n → ℤ) (k d : ℕ) (Bz : Matrix (Fin d) (Fin n) ℤ)
    (A : Matrix (Fin d) (Fin d) ℤ) (D Dm : ℤ) (e : Fin n → ℤ) : Prop where
  hd : d + (k + 1) = n
  hd2 : 2 ≤ d
  perp : ∀ j, j < k + 1 → Bz *ᵥ hs j = 0
  det : (Bz * Bzᵀ).det = D
  Dpos : 0 < D
  adj : (Bz * Bzᵀ).adjugate = A
  e0 : ∀ j, j < k → ∑ i, e i * hs j i = 0
  e1 : ∑ i, e i * hs k i = 1
  dm : D * (e ⬝ᵥ e) - (Bz *ᵥ e) ⬝ᵥ (A *ᵥ (Bz *ᵥ e)) = Dm
  Dmpos : 0 < Dm

namespace LFacts

variable {hs : ℕ → Fin n → ℤ} {k d : ℕ} {Bz : Matrix (Fin d) (Fin n) ℤ} {A : Matrix (Fin d) (Fin d) ℤ}
  {D Dm : ℤ} {e : Fin n → ℤ}

theorem hk1 (F : LFacts hs k d Bz A D Dm e) : k + 1 < n - 1 := by
  have := F.hd; have := F.hd2; omega

theorem span (F : LFacts hs k d Bz A D Dm e) (v : Fin n → ℤ) (hF : IsFlag v hs) :
    Submodule.span ℝ (Set.range fun i => tl ((Bz.map (Int.cast : ℤ → ℝ)) i)) = (Lsp hs (k + 1))ᗮ :=
  rows_span v hs hF k (by have := F.hk1; omega) F.hd _
    (by rw [det_cast, F.det]; exact isUnit_iff_ne_zero.2 (by exact_mod_cast F.Dpos.ne'))
    (fun i j hj => by rw [inner_rows, F.perp j hj]; simp)

/-- `m_{k+1} = N / D` -/
theorem mm_eq (F : LFacts hs k d Bz A D Dm e) (v : Fin n → ℤ) (hF : IsFlag v hs) :
    mm hs (k + 1) = ((qN Bz A (hs (k + 1)) : ℤ) : ℝ) / (D : ℝ) := by
  rw [mm, proj, emb_eq, norm_proj_int Bz _ (F.span v hF) (by rw [F.det]; exact F.Dpos), F.adj, F.det]

theorem Npos (F : LFacts hs k d Bz A D Dm e) (v : Fin n → ℤ) (hF : IsFlag v hs) :
    0 < qN Bz A (hs (k + 1)) := by
  have hm := mm_pos v hs hF (k + 1) F.hk1
  rw [F.mm_eq v hF] at hm
  have hDr : (0 : ℝ) < D := by exact_mod_cast F.Dpos
  exact_mod_cast (div_pos_iff_of_pos_right hDr).1 hm

/-- **R+** at any level -/
theorem rplus (F : LFacts hs k d Bz A D Dm e) (v : Fin n → ℤ) (hF : IsFlag v hs) :
    D * D ≤ qN Bz A (hs (k + 1)) * Dm +
      Gen5.dist ((Bz *ᵥ hs (k + 1)) ⬝ᵥ (A *ᵥ (Bz *ᵥ e))) D *
      Gen5.dist ((Bz *ᵥ hs (k + 1)) ⬝ᵥ (A *ᵥ (Bz *ᵥ e))) D := by
  have key := rplus_link_int v hs hF k F.hk1 Bz (F.span v hF) (by rw [F.det]; exact F.Dpos) e F.e0 F.e1
    (proj_ne_zero v hs hF k (by have := F.hk1; omega)) (proj_ne_zero v hs hF (k + 1) F.hk1)
    (by rw [F.adj, F.det, F.dm]; exact F.Dmpos)
  rw [F.adj, F.det, F.dm] at key
  exact key

/-- **(R) / KZ** at any level: `3 D² ≤ 4 Dm N` -/
theorem kz (F : LFacts hs k d Bz A D Dm e) (v : Fin n → ℤ) (hF : IsFlag v hs) :
    3 * D * D ≤ 4 * Dm * qN Bz A (hs (k + 1)) := by
  have key := F.rplus v hF
  obtain ⟨d0, d1⟩ := Gen5.two_dist_le ((Bz *ᵥ hs (k + 1)) ⬝ᵥ (A *ᵥ (Bz *ᵥ e))) D F.Dpos
  nlinarith

/-- **primitivity** at any level (integer right inverse `X`) -/
theorem prim (F : LFacts hs k d Bz A D Dm e) (v : Fin n → ℤ) (hF : IsFlag v hs)
    (X : Matrix (Fin n) (Fin d) ℤ) (hBX : Bz * X = 1) (g : ℤ) (w : Fin d → ℤ)
    (hc : Bz *ᵥ hs (k + 1) = g • w) : g ∣ 1 :=
  prim_child v hs hF k F.hk1 Bz X hBX (ker_of_span hs k Bz (F.span v hF)) g w hc

/-- **ellipsoid (Lemma 14.2)** at any level, for an alive ball `(x, r/2³⁰)` and any constant `cn/cd ≥ C_{d-1}` -/
theorem ell (F : LFacts hs k d Bz A D Dm e) (v : Fin n → ℤ) (hv : v ≠ 0) (hF : IsFlag v hs) (θ : ℝ)
    (hNL : ¬ ∃ t : ℝ, ∀ j, θ ≤ dZ ((v j : ℝ) * t))
    (r : ℤ) (x : E n) (hx : x ∈ (Lsp hs (k + 1))ᗮ) (hr : 0 ≤ (r : ℝ) / 2 ^ 30)
    (hball : ∀ j : Fin n, (r : ℝ) / 2 ^ 30 *
      ‖(Lsp hs (k + 1))ᗮ.starProjection (EuclideanSpace.single j (1 : ℝ))‖ ≤ dZ (x j) - θ)
    (cn cd : ℤ) (hcd : 0 < cd) (hC : tailC (d - 1) ≤ (cn : ℝ) / cd) :
    4 * cd * r * r * qN Bz A (hs (k + 1)) < cn * D * P60 := by
  by_contra hcon
  push_neg at hcon
  apply hNL
  have hint : ∀ i < k + 1, ∃ z : ℤ, ⟪emb (hs i), x⟫ = z := fun i hi =>
    ⟨0, by rw [Int.cast_zero]; exact Submodule.inner_right_of_mem_orthogonal (mem_Lsp_of_lt hs hi) hx⟩
  refine alive_lonely v hv hs hF (k + 1) (by have := F.hk1; omega) x hint θ _ hr hball ?_
  have hm := F.mm_eq v hF
  have hNr : (0 : ℝ) < qN Bz A (hs (k + 1)) := by exact_mod_cast F.Npos v hF
  have hDr : (0 : ℝ) < D := by exact_mod_cast F.Dpos
  have hcdr : (0 : ℝ) < cd := by exact_mod_cast hcd
  have e1 : k + 1 + (d - 1) = n - 1 := by have := F.hd; have := F.hd2; omega
  have htail := tail_geom v hs hF (k + 1) (d - 1) (by omega)
  rw [e1] at htail
  refine htail.trans ?_
  have hc : (cn : ℝ) * D * 2 ^ 60 ≤ 4 * cd * r * r * qN Bz A (hs (k + 1)) := by
    rw [← P60_real]; exact_mod_cast hcon
  have hmp := mm_pos v hs hF (k + 1) F.hk1
  refine (div_le_div_of_nonneg_right hC (by positivity)).trans ?_
  rw [hm]
  have e2 : (cn : ℝ) / cd / (4 * ((qN Bz A (hs (k + 1)) : ℤ) / (D : ℝ))) =
      cn * D / (4 * cd * (qN Bz A (hs (k + 1)) : ℤ)) := by
    field_simp
  rw [e2, div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

/-- **descent**: the next level is again a level (rows `M·Bz`, `D' = N`, `Dm' = D`, `e' = y·Bz`). -/
theorem descend {d : ℕ} {Bz : Matrix (Fin (d + 1)) (Fin n) ℤ} {A : Matrix (Fin (d + 1)) (Fin (d + 1)) ℤ}
    (F : LFacts hs k (d + 1) Bz A D Dm e) (v : Fin n → ℤ) (hF : IsFlag v hs) (hd2 : 2 ≤ d)
    (M : Matrix (Fin d) (Fin (d + 1)) ℤ) (hM : M *ᵥ (Bz *ᵥ hs (k + 1)) = 0)
    (hdet : (M * (Bz * Bzᵀ) * Mᵀ).det = qN Bz A (hs (k + 1)))
    (y : Fin (d + 1) → ℤ) (hy : y ⬝ᵥ (Bz *ᵥ hs (k + 1)) = 1)
    (hdm : qN Bz A (hs (k + 1)) * ((y ᵥ* Bz) ⬝ᵥ (y ᵥ* Bz)) -
      ((M * Bz) *ᵥ (y ᵥ* Bz)) ⬝ᵥ (((M * Bz) * (M * Bz)ᵀ).adjugate *ᵥ ((M * Bz) *ᵥ (y ᵥ* Bz))) = D) :
    LFacts hs (k + 1) d (M * Bz) ((M * Bz) * (M * Bz)ᵀ).adjugate (qN Bz A (hs (k + 1))) D (y ᵥ* Bz) where
  hd := by have := F.hd; omega
  hd2 := hd2
  perp := fun j hj => by
    rw [← mulVec_mulVec]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with h | h
    · rw [F.perp j h, mulVec_zero]
    · rw [h]; exact hM
  det := by
    have : M * Bz * (M * Bz)ᵀ = M * (Bz * Bzᵀ) * Mᵀ := by
      rw [transpose_mul]; simp only [Matrix.mul_assoc]
    rw [this]; exact hdet
  Dpos := F.Npos v hF
  adj := rfl
  e0 := fun j hj => by
    show (y ᵥ* Bz) ⬝ᵥ hs j = 0
    rw [← dotProduct_mulVec, F.perp j hj, dotProduct_zero]
  e1 := by
    show (y ᵥ* Bz) ⬝ᵥ hs (k + 1) = 1
    rw [← dotProduct_mulVec]; exact hy
  dm := hdm
  Dmpos := F.Dpos

end LFacts

/-! ### the level constants of Check6 / Top6 are `tailC` -/

example : tailC 1 ≤ ((1 : ℤ) : ℝ) / (1 : ℤ) := by norm_num [tailC, Finset.sum_range_succ]
example : tailC 2 ≤ ((21 : ℤ) : ℝ) / (9 : ℤ) := by norm_num [tailC, Finset.sum_range_succ]
example : tailC 3 ≤ ((111 : ℤ) : ℝ) / (27 : ℤ) := by norm_num [tailC, Finset.sum_range_succ]
example : tailC 4 ≤ ((525 : ℤ) : ℝ) / (81 : ℤ) := by norm_num [tailC, Finset.sum_range_succ]

end Gen5.Flag

#print axioms Gen5.Flag.LFacts.rplus
#print axioms Gen5.Flag.LFacts.kz
#print axioms Gen5.Flag.LFacts.prim
#print axioms Gen5.Flag.LFacts.ell
#print axioms Gen5.Flag.LFacts.descend
#print axioms Gen5.Flag.tail_geom
