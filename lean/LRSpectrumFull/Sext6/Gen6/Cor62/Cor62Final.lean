import LRSpectrumFull.Sext6.Gen6.Main
import LRSpectrumFull.Sext6.Gen6.Cor62.Cor62

open Gen6 Gen6L LRSpectrumFull

/-! Conjecture 6.2 of Cordella (arXiv:2609.03444) for six speeds, unconditionally (2026-12-12): the classification
`thm_1_10_uncond` discharges the hypothesis of `Gen6.Cor62.cor_6_2_odd_den_of_class`. -/

theorem cor_6_2_odd_den (v : Fin 6 → ℤ) (hpos : ∀ i, 0 < v i) (hinj : Function.Injective v)
    (hprim : Sext6.Primitive v) (hnl : ¬ Lonely6 v) :
    ∃ r : ℚ, ML v = (r : ℝ) ∧ Odd r.den :=
  Gen6.Cor62.cor_6_2_odd_den_of_class
    (fun v hpos hinj hprim h => (thm_1_10_uncond v hpos hinj hprim).1 h) v hpos hinj hprim hnl
