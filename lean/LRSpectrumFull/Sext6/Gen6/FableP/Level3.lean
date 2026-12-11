import LRSpectrumFull.Sext6.Gen6.FableP.Level2

/-!
# Generic level: box from ellipsoid; the top constants (lane B, 2026-12-10)

* `tailC_four : tailC 4 = 175/27` (= 525/81): the depth-1 ellipsoid constant `C₄` at `d = 5` (no slack).
* `LFacts.ell_box`: ellipsoid `4 cd r² N < cn D 2^60` + box test `cn G_ii 2^60 < B1² 4 r² cd` ⇒ `|c_i| < B1`.
* `LFacts.top_ell_box` (`k = 0`, `d = 5`, `cn/cd = 525/81`): from a ball point, the depth-1 ellipsoid and box
  (the `inEll1`/`box1OK` inequalities in matrix form).
-/

namespace Gen5.Flag

open Matrix

theorem tailC_four : tailC 4 = 175 / 27 := by
  norm_num [tailC, Finset.sum_range_succ]

namespace LFacts

variable {n : ℕ} {hs : ℕ → Fin n → ℤ} {k d : ℕ} {Bz : Matrix (Fin d) (Fin n) ℤ} {A : Matrix (Fin d) (Fin d) ℤ}
  {D Dm : ℤ} {e : Fin n → ℤ}

theorem ell_box (F : LFacts hs k d Bz A D Dm e) (v : Fin n → ℤ) (hF : IsFlag v hs)
    (r cn cd : ℤ) (hcd : 0 < cd) (hcn : 0 ≤ cn)
    (hell : 4 * cd * r * r * qN Bz A (hs (k + 1)) < cn * D * P60)
    (i : Fin d) (B1 : ℤ) (hB1 : 0 < B1) (hb : cn * (Bz * Bzᵀ) i i * P60 < B1 * B1 * 4 * r * r * cd) :
    |(Bz *ᵥ hs (k + 1)) i| < B1 := by
  have hspan := F.span v hF
  have hcs := cs_n Bz _ hspan (by rw [F.det]; exact F.Dpos) (hs (k + 1)) i
  rw [F.det, F.adj] at hcs
  set c := (Bz *ᵥ hs (k + 1)) i
  set N := qN Bz A (hs (k + 1))
  set g := (Bz * Bzᵀ) i i
  have hD := F.Dpos
  have hg0 : 0 ≤ g := by
    simp only [g, mul_apply, transpose_apply]; exact Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  have hP60 : (0 : ℤ) < P60 := by norm_num [P60]
  have hrr : 0 ≤ 4 * cd * r * r := by have := mul_self_nonneg r; nlinarith
  have h1' : c * c * D * (4 * cd * r * r) ≤ g * N * (4 * cd * r * r) := mul_le_mul_of_nonneg_right hcs hrr
  have h2' : g * (4 * cd * r * r * N) ≤ g * (cn * D * P60) := mul_le_mul_of_nonneg_left hell.le hg0
  have h3' : cn * g * P60 * D < B1 * B1 * 4 * r * r * cd * D := by
    have := mul_lt_mul_of_pos_right hb hD; linarith
  have h4 : c * c < B1 * B1 := by
    by_contra hcc; push_neg at hcc
    have : B1 * B1 * (4 * cd * r * r * D) ≤ c * c * (4 * cd * r * r * D) :=
      mul_le_mul_of_nonneg_right hcc (by positivity)
    nlinarith
  exact abs_lt_of_sq_lt_sq' (by nlinarith : c ^ 2 < B1 ^ 2) hB1.le |>.elim (fun h1 h2 => abs_lt.2 ⟨h1, h2⟩)

/-- **depth-1 (top) ellipsoid and box**, `k = 0`, `d = 5`, constant `525/81`. -/
theorem top_ell_box {B5 : Matrix (Fin 5) (Fin n) ℤ} {A5 : Matrix (Fin 5) (Fin 5) ℤ}
    (F : LFacts hs 0 5 B5 A5 D Dm e) (v : Fin n → ℤ) (hv : v ≠ 0) (hF : IsFlag v hs) (θ : ℝ)
    (hNL : ¬ ∃ t : ℝ, ∀ j, θ ≤ dZ ((v j : ℝ) * t))
    (r : ℤ) (x : E n) (hx : x ∈ (Lsp hs 1)ᗮ) (hr : 0 ≤ (r : ℝ) / 2 ^ 30)
    (hball : ∀ j : Fin n, (r : ℝ) / 2 ^ 30 *
      ‖(Lsp hs 1)ᗮ.starProjection (EuclideanSpace.single j (1 : ℝ))‖ ≤ dZ (x j) - θ) :
    4 * r * r * qN B5 A5 (hs 1) * 81 < 525 * D * P60 ∧
    ∀ (i : Fin 5) (B1 : ℤ), 0 < B1 → 525 * (B5 * B5ᵀ) i i * P60 < B1 * B1 * 4 * r * r * 81 →
      |(B5 *ᵥ hs 1) i| < B1 := by
  have hell := F.ell v hv hF θ hNL r x hx hr hball 525 81 (by norm_num)
    (by rw [tailC_four]; norm_num)
  refine ⟨by linarith, fun i B1 hB1 hb => F.ell_box v hF r 525 81 (by norm_num) (by norm_num) hell i B1 hB1 hb⟩

end LFacts

end Gen5.Flag

#print axioms Gen5.Flag.tailC_four
#print axioms Gen5.Flag.LFacts.ell_box
#print axioms Gen5.Flag.LFacts.top_ell_box
