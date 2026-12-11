import LRSpectrumFull.Sext6.Gen6.TopData.N9d
import LRSpectrumFull.Sext6.Gen6.TopAsm6

namespace Gen6.Top

set_option Elab.async false

theorem node9_s12_r0 : rowOK node9 (6, 0) (0, 6) ([] : List TChild) = true := by decide +kernel

theorem node9_s12_r1 : rowOK node9 (6, 0) (0, 5) ([] : List TChild) = true := by decide +kernel

theorem node9_s12_r2 : rowOK node9 (6, 0) (0, 4) ([] : List TChild) = true := by decide +kernel

theorem node9_s12_r3 : rowOK node9 (6, 0) (0, 3) ([] : List TChild) = true := by decide +kernel

theorem node9_s12_r4 : rowOK node9 (6, 0) (0, 2) ([] : List TChild) = true := by decide +kernel

theorem node9_s12_r5 : rowOK node9 (6, 0) (0, 1) ([] : List TChild) = true := by decide +kernel

theorem node9_s12_r6 : rowOK node9 (6, 0) (0, 0) ([] : List TChild) = true := by decide +kernel

theorem node9_s12_r7 : rowOK node9 (6, 0) (1, 0) ([] : List TChild) = true := by decide +kernel

theorem node9_s12_r8 : rowOK node9 (6, 0) (2, 0) ([] : List TChild) = true := by decide +kernel

theorem node9_s12_r9 : rowOK node9 (6, 0) (3, 0) ([] : List TChild) = true := by decide +kernel

theorem node9_s12_r10 : rowOK node9 (6, 0) (4, 0) ([] : List TChild) = true := by decide +kernel

theorem node9_s12_r11 : rowOK node9 (6, 0) (5, 0) ([] : List TChild) = true := by decide +kernel

theorem node9_s12_r12 : rowOK node9 (6, 0) (6, 0) ([] : List TChild) = true := by decide +kernel

theorem node9_s12 : sliceOK node9 (6, 0) ([] : List TChild) = true :=
  slice_of_rows node9 6 ([] : List TChild) 6 6 6 6 7 rfl
    (by rw [show rowsOf 6 6 = [(0, 6), (0, 5), (0, 4), (0, 3), (0, 2), (0, 1), (0, 0), (1, 0), (2, 0), (3, 0), (4, 0), (5, 0), (6, 0)] from rfl]; simp only [List.all_cons, List.all_nil, Bool.and_true, node9_s12_r0, node9_s12_r1, node9_s12_r2, node9_s12_r3, node9_s12_r4, node9_s12_r5, node9_s12_r6, node9_s12_r7, node9_s12_r8, node9_s12_r9, node9_s12_r10, node9_s12_r11, node9_s12_r12])
    (by decide +kernel)

end Gen6.Top
