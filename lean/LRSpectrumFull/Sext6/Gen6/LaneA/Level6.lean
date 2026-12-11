import LRSpectrumFull.Sext6.Gen6.LaneA.Top6Sound
import LRSpectrumFull.Sext6.Gen6.FableP.Level2
import LRSpectrumFull.Sext6.Gen6.FableP.Bordered

/-!
# Gen6 lane A: the two upper levels as `LFacts` instances   (2026-12-10)

* `top_lfacts`: `nodeCore T` and `hs 0 = h₁` ⇒ `LFacts hs 0 5 (Bz T) (Am T) T.D 1 e`;
* `rep_lfacts`: `repDataOK R`, `hs 0 = h₁`, `hs 1 = h₂` ⇒ `LFacts hs 1 4 (LM R.b 4 6) (LM R.adj 4 4) R.D R.Dm e`.
-/

namespace Gen6.Top

open Matrix

/-- list Gram data with `adjOKL` ⇒ matrix determinant and adjugate -/
theorem gram_det_adj {m k : ℕ} (b : List (List Int)) (lb : b.length = m) (lr : ∀ r ∈ b, r.length = k)
    (A : List (List Int)) (D : Int) (hD : D = detL m (gram b)) (hDpos : 0 < D)
    (hadj : adjOKL m (gram b) A D = true) :
    (Gen5.LM.toM b m k * (Gen5.LM.toM b m k)ᵀ).det = D ∧
      (Gen5.LM.toM b m k * (Gen5.LM.toM b m k)ᵀ).adjugate = Gen5.LM.toM A m m := by
  simp only [adjOKL, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at hadj
  obtain ⟨⟨⟨lG, la⟩, lar⟩, hA⟩ := hadj
  have lgr : ∀ r ∈ gram b, r.length = m := by
    intro r hr; obtain ⟨r0, -, rfl⟩ := List.mem_map.1 hr; simp [lb]
  have hG : Gen5.LM.toM (gram b) m m = Gen5.LM.toM b m k * (Gen5.LM.toM b m k)ᵀ := gram_toM b lb lr
  have eD : (Gen5.LM.toM b m k * (Gen5.LM.toM b m k)ᵀ).det = D := by rw [hD, detL_eq m _ lG lgr, hG]
  have lar' : ∀ r ∈ A, r.length = m := fun r h => by simpa using lar r h
  have hmul : Gen5.LM.toM b m k * (Gen5.LM.toM b m k)ᵀ * Gen5.LM.toM A m m =
      (Gen5.LM.toM b m k * (Gen5.LM.toM b m k)ᵀ).det • (1 : Matrix (Fin m) (Fin m) ℤ) := by
    rw [eD, ← hG]
    ext i j
    have h := hA i i.2 j j.2
    rw [dot_VN (n := m) _ _ (by simp [col, la]), col_toM A la] at h
    rw [mul_apply, smul_apply, one_apply, smul_eq_mul]
    simp only [dotProduct, VN] at h
    simp only [Gen5.LM.toM]
    rw [h]; split_ifs with h1 h2 h2 <;> simp_all [Fin.ext_iff]
  exact ⟨eD, (adj_of_mul _ _ hmul (by rw [eD]; exact hDpos.ne')).symm⟩

theorem top_lfacts (T : TNode) (hT : nodeCore T = true) (hs : ℕ → Fin 6 → ℤ) (h0 : hs 0 = VN 6 T.h1) :
    Gen5.Flag.LFacts hs 0 5 (Bz T) (Am T) T.D 1 (VN 6 T.e) := by
  have hN := node_facts T hT
  exact {
    hd := rfl
    hd2 := by norm_num
    perp := fun j hj => by
      have : j = 0 := by omega
      subst this; rw [h0]; exact hN.perp
    det := hN.det
    Dpos := hN.Dpos
    adj := hN.adj
    e0 := fun j hj => absurd hj (by omega)
    e1 := by rw [h0]; simpa [dotProduct] using hN.eh
    dm := hN.dm
    Dmpos := by norm_num }

theorem rep_lfacts (R : Rep6) (hR : repDataOK R = true) (hs : ℕ → Fin 6 → ℤ)
    (h0 : hs 0 = VN 6 R.h1) (h1 : hs 1 = VN 6 R.h2) :
    Gen5.Flag.LFacts hs 1 4 (Gen5.LM.toM R.b 4 6) (Gen5.LM.toM R.adj 4 4) R.D R.Dm (VN 6 R.e) := by
  simp only [repDataOK, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true] at hR
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨lh1, lh2⟩, lb⟩, lr⟩, -⟩, hperp⟩, he1⟩, he2⟩, le⟩, hg⟩, hD⟩, hDpos⟩, hadj⟩,
    -⟩, hDm⟩, hDmpos⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := hR
  rw [hg] at hD hadj
  obtain ⟨eD, eA⟩ := gram_det_adj R.b lb lr R.adj R.D hD hDpos hadj
  have hrow : ∀ (x : List Int), x.length = 6 → (∀ r ∈ R.b, dot r x = 0) →
      Gen5.LM.toM R.b 4 6 *ᵥ VN 6 x = 0 := by
    intro x hx hz
    rw [mulVec_toM R.b lb x hx]; funext i
    have hi : (i : ℕ) < R.b.length := by omega
    have := hz _ (List.getElem_mem hi)
    simp only [VN, matVec, Pi.zero_apply, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_getElem hi, Option.map_some, Option.getD_some]
    exact this
  exact {
    hd := rfl
    hd2 := by norm_num
    perp := fun j hj => by
      rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
      · rw [h0]; exact hrow _ lh1 fun r h => (hperp r h).1
      · rw [h1]; exact hrow _ lh2 fun r h => (hperp r h).2
    det := eD
    Dpos := hDpos
    adj := eA
    e0 := fun j hj => by
      have : j = 0 := by omega
      subst this; rw [h0, ← he1, dot_VN _ _ lh1]; rfl
    e1 := by rw [h1, ← he2, dot_VN _ _ lh2]; rfl
    dm := by
      rw [hDm, ← eD, ← eA]
      have := Gen6.bordered_detL R.b R.e 4 6 lb lr le (by rw [show Gen6.LM R.b 4 6 = Gen5.LM.toM R.b 4 6 from rfl, eD]; exact hDpos.ne')
      exact this.symm
    Dmpos := hDmpos }

end Gen6.Top

#print axioms Gen6.Top.top_lfacts
#print axioms Gen6.Top.rep_lfacts
