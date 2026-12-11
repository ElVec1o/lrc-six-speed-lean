import LRSpectrumFull.Sext6.Gen6.LaneA.LineGen
import LRSpectrumFull.Sext6.Gen6.LaneB.Surv3Comp6
import LRSpectrumFull.Sext6.Gen6.Top6
import LRSpectrumFull.Sext6.Gen6.LaneB.MkNFShape6

/-!
# Gen6 lane A: completeness of the top-level box enumeration (`fullRest`, `normRest`, `survSlice`)

Every class of the box whose pair encoding passes `keepF` is listed (via `lineSurv_memG`).
-/

namespace Gen6.LB

open Gen6 Gen6.Top

/-- the shape hypotheses of `lineSurv_memG` for total class length `L + 1` -/
structure FShape (b : List (List Int)) (J : List (Nat × List Int)) (F : NF) (L : Nat) : Prop where
  ts : ∀ t ∈ F.adjT, t.2.2.1 ≤ t.2.2.2 ∧ t.2.2.2 ≤ L
  ab : F.ab.length = L + 1
  bs : ∀ bl ∈ F.bs, bl.1.length = L + 1 ∧ (bl.1.getD L (0, 0)).2 = 0
  D : 0 < F.D
  Uy : F.uy = J.map fun q => q.2.map fun x => (pos x, neg x)
  Ub : F.ub = b.map fun row => J.map fun q => (pos (row.getD q.1 0), neg (row.getD q.1 0))
  b3 : b.length = L + 1
  J3 : ∀ q ∈ J, q.2.length = L + 1

theorem fullRest_complete (b : List (List Int)) (J : List (Nat × List Int)) (F : NF) (L : Nat)
    (hS : FShape b J F L) :
    ∀ (t : List Int) (pre : List (Nat × Nat)) (Bs : List Nat), t ≠ [] → t.length = Bs.length →
      pre.length + t.length = L + 1 →
      (∀ i, i < t.length → (t.getD i 0).natAbs ≤ Bs.getD i 0) →
      keepF b J F (pre ++ t.map pp) = true →
      pre.map toI ++ t ∈ fullRest F pre Bs := by
  intro t
  induction t with
  | nil => intro _ _ h; exact absurd rfl h
  | cons z t ih =>
    intro pre Bs _ hlen hL hB hk
    cases Bs with
    | nil => simp at hlen
    | cons B Bs =>
      have hB0 : z.natAbs ≤ B := by simpa using hB 0 (by simp)
      cases t with
      | nil =>
        cases Bs with
        | cons _ _ => simp at hlen
        | nil =>
          simp only [fullRest]
          have := lineSurv_memG b J F pre L (by simp at hL; omega) hS.ts hS.ab hS.bs hS.D hS.Uy hS.Ub hS.b3 hS.J3
            (rangeZP B) (pp z) (mem_rangeZP B z hB0) (pp_canon z) (by simpa using hk)
          simpa [toI_pp] using this
      | cons z' t' =>
        cases Bs with
        | nil => simp at hlen
        | cons B' Bs' =>
          simp only [fullRest, List.mem_flatMap]
          refine ⟨pp z, mem_rangeZP B z hB0, ?_⟩
          have := ih (pre ++ [pp z]) (B' :: Bs') (by simp) (by simpa using hlen) (by simp at hL ⊢; omega)
            (fun i hi => by simpa using hB (i + 1) (by simp at hi ⊢; omega)) (by simpa using hk)
          simpa [toI_pp] using this

/-- normalised tails behind an all-zero prefix -/
def normT : List Int → Prop
  | [] => False
  | z :: t => 0 < z ∨ (z = 0 ∧ normT t)

theorem normRest_complete (b : List (List Int)) (J : List (Nat × List Int)) (F : NF) (L : Nat)
    (hS : FShape b J F L) :
    ∀ (t : List Int) (pre : List (Nat × Nat)) (Bs : List Nat), normT t → t.length = Bs.length →
      pre.length + t.length = L + 1 →
      (∀ i, i < t.length → (t.getD i 0).natAbs ≤ Bs.getD i 0) →
      keepF b J F (pre ++ t.map pp) = true →
      pre.map toI ++ t ∈ normRest F pre Bs := by
  intro t
  induction t with
  | nil => intro _ _ h; exact h.elim
  | cons z t ih =>
    intro pre Bs hn hlen hL hB hk
    cases Bs with
    | nil => simp at hlen
    | cons B Bs =>
      have hB0 : z.natAbs ≤ B := by simpa using hB 0 (by simp)
      cases t with
      | nil =>
        cases Bs with
        | cons _ _ => simp at hlen
        | nil =>
          have hz : 0 < z := by simpa [normT] using hn
          simp only [normRest]
          have := lineSurv_memG b J F pre L (by simp at hL; omega) hS.ts hS.ab hS.bs hS.D hS.Uy hS.Ub hS.b3 hS.J3
            (rangePP B) (pp z) (mem_rangePP B z hz hB0) (pp_canon z) (by simpa using hk)
          simpa [toI_pp] using this
      | cons z' t' =>
        cases Bs with
        | nil => simp at hlen
        | cons B' Bs' =>
          simp only [normRest, List.mem_append, List.mem_flatMap]
          rcases hn with hz | ⟨rfl, hn'⟩
          · right
            refine ⟨pp z, mem_rangePP B z hz hB0, ?_⟩
            have := fullRest_complete b J F L hS (z' :: t') (pre ++ [pp z]) (B' :: Bs') (by simp)
              (by simpa using hlen) (by simp at hL ⊢; omega)
              (fun i hi => by simpa using hB (i + 1) (by simp at hi ⊢; omega)) (by simpa using hk)
            simpa [toI_pp] using this
          · left
            have := ih (pre ++ [(0, 0)]) (B' :: Bs') hn' (by simpa using hlen) (by simp at hL ⊢; omega)
              (fun i hi => by simpa using hB (i + 1) (by simp at hi ⊢; omega)) (by simpa [pp_zero] using hk)
            simpa [toI_00] using this

/-- `FShape` for the record built by `mkNF` (any length; generalises lane B's `mkNF_*` facts). -/
theorem fshape_mkNF (Lv : Lvl) (adj : List (List Int)) (ab : List Int) (D Dm r : Int) (balls : List Ball)
    (b : List (List Int)) (J : List (Nat × List Int)) (L : Nat)
    (hab : ab.length = L + 1) (hballs : ∀ bl ∈ balls, bl.t.length = L + 1) (hD : 0 < D)
    (hb3 : b.length = L + 1) (hJ3 : ∀ q ∈ J, q.2.length = L + 1) :
    FShape b J (mkNF Lv adj ab D Dm r balls b J) L where
  ts := by
    intro t ht
    have := mkAdjT_shape adj ab.length t ht
    omega
  ab := by simp [mkNF, hab]
  bs := by
    intro bl hbl
    simp only [mkNF, List.mem_map] at hbl
    obtain ⟨x, hx, rfl⟩ := hbl
    refine ⟨by simp [hballs x hx], ?_⟩
    rw [List.getD_eq_getElem?_getD, List.getElem?_map]
    rcases x.t[L]? with _ | v <;> rfl
  D := by simp only [mkNF]; omega
  Uy := rfl
  Ub := rfl
  b3 := hb3
  J3 := hJ3

end Gen6.LB
#print axioms Gen6.LB.normRest_complete
#print axioms Gen6.LB.lineSurv_memG
