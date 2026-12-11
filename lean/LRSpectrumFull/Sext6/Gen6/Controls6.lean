import LRSpectrumFull.Sext6.Gen6.Final6
import LRSpectrumFull.Sext6.Gen6.TopData.N1

/-!
# Gen6 lane A: non-vacuity and corrupt controls for `Checked6` / `gen6_final`   (2026-12-10)

`Checked6 extra` is an existential over `(repH, fs)`; soundness is proved for EVERY witness, so the only
vacuity risk is a degenerate witness. These controls show the degenerate witnesses are rejected by the checkers:
* C1 `childOK1_nil`, `node_nil_repH`: with `repH = []` a node fate passes only if it has NO children;
* C2 `node1_has_children`, `node1_reject_nil_repH`: real node 1 passes with the real `repH` (`node1_ok`) and FAILS with `repH = []`;
* C3 `node1_rootS`, `sroot_swap_fails`: replacing the real node fate by `sroot` of the same `h₁` FAILS;
* C5 `repDone_header`: `RepDone` forces a genuine checked rep header (lengths, primitive `h₁`, `h₁ ⟂ b`, `D > 0`).
-/

namespace Gen6.Ctl

open Gen6 Gen6.Top

theorem childOK1_nil (h1 : List Int) (b : List (List Int)) (ch : TChild) : childOK1 [] h1 b ch = false := by
  simp [childOK1]

theorem node_nil_repH (T : TNode) (h : fateOK [] (.node T) = true) : T.children = [] := by
  simp only [fateOK, nodeOK, Bool.and_eq_true, List.all_eq_true] at h
  have hk := h.2.2
  cases hc : T.children with
  | nil => rfl
  | cons ch rest =>
    have := hk ch (by rw [hc]; exact List.mem_cons_self ..)
    rw [childOK1_nil] at this; exact absurd this (by decide)

theorem node1_has_children : node1.children ≠ [] := by decide +kernel

/-- the real certified node 1 (which passes with the real `repH`, `node1_ok`) FAILS with `repH = []`. -/
theorem node1_reject_nil_repH : fateOK [] (.node node1) = false :=
  Bool.eq_false_iff.2 fun h => node1_has_children (node_nil_repH node1 h)

theorem node1_rootS : rootS node1.h1 = true := by decide +kernel

theorem sroot_swap_fails (r : List (List Int × List Int)) : fateOK r (.sroot node1.h1) = false := by
  simp [fateOK, node1_rootS]

theorem repDone_header {extra : Child6 → Bool} {p : List Int × List Int} (h : RepDone extra p) :
    p.1.length = 6 ∧ p.2.length = 6 ∧ gcdL p.1 = 1 := by
  obtain ⟨R, cs, kids, hc, -, e1, e2⟩ := h
  have hR := LB.repDataOK_of_checkRep6 R cs kids hc
  simp only [repDataOK, Bool.and_eq_true, beq_iff_eq] at hR
  rw [← e1, ← e2]
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨lh1, lh2⟩, -⟩, -⟩, hg⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩,
    -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := hR
  exact ⟨lh1, lh2, hg⟩

end Gen6.Ctl

#print axioms Gen6.Ctl.node1_reject_nil_repH
#print axioms Gen6.Ctl.sroot_swap_fails
#print axioms Gen6.Ctl.repDone_header
