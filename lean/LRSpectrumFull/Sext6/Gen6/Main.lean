import LRSpectrumFull.Sext6.Gen6.Shards.Checked
import LRSpectrumFull.Sext6.Gen6.LaneB.Fidelity6
import LRSpectrumFull.Sext6.Gen6.LaneA.Cover6
import LRSpectrumFull.Sext6.Gen6.Final6

open Gen6 Gen6L LRSpectrumFull

/-! Phase 2 (2026-12-11): unconditional six-speed theorems from the kernel-checked certificate. -/

theorem gen6_final_uncond (v : Fin 6 → ℤ) (hv : Gen6.Adm6 v) :
    ¬ Gen6L.Lonely6 v ↔ Gen6L.Exc6 v :=
  Gen6.gen6_final Gen6.checked6 v hv

theorem thm_1_10_uncond (v : Fin 6 → ℤ) (hpos : ∀ i, 0 < v i) (hinj : Function.Injective v)
    (hprim : Sext6.Primitive v) : ML v < 1 / 6 ↔ Gen6.Fidelity.Thm110List v :=
  Gen6.Fidelity.thm_1_10 Gen6.checked6 Gen6.Cov.hTopNode v hpos hinj hprim

#print axioms Gen6.checked6
#print axioms Gen6.gen6_final
#print axioms Gen6.Fidelity.thm_1_10
#print axioms gen6_final_uncond
#print axioms thm_1_10_uncond
