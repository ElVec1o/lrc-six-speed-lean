import LRSpectrumFull.Sext6.Gen6.TopData.N1d
import LRSpectrumFull.Sext6.Gen6.TopAsm6

namespace Gen6.Top

set_option Elab.async false

theorem node1_s12_r0 : rowOK node1 (6, 0) (0, 6) ([] : List TChild) = true := by decide +kernel

theorem node1_s12_r1 : rowOK node1 (6, 0) (0, 5) ([] : List TChild) = true := by decide +kernel

theorem node1_s12_r2 : rowOK node1 (6, 0) (0, 4) ([] : List TChild) = true := by decide +kernel

theorem node1_s12_r3 : rowOK node1 (6, 0) (0, 3) ([] : List TChild) = true := by decide +kernel

theorem node1_s12_r4 : rowOK node1 (6, 0) (0, 2) ([] : List TChild) = true := by decide +kernel

theorem node1_s12_r5 : rowOK node1 (6, 0) (0, 1) ([] : List TChild) = true := by decide +kernel

theorem node1_s12_r6 : rowOK node1 (6, 0) (0, 0) ([] : List TChild) = true := by decide +kernel

theorem node1_s12_r7 : rowOK node1 (6, 0) (1, 0) ([] : List TChild) = true := by decide +kernel

theorem node1_s12_r8 : rowOK node1 (6, 0) (2, 0) ([] : List TChild) = true := by decide +kernel

theorem node1_s12_r9 : rowOK node1 (6, 0) (3, 0) ([] : List TChild) = true := by decide +kernel

theorem node1_s12_r10 : rowOK node1 (6, 0) (4, 0) ([] : List TChild) = true := by decide +kernel

theorem node1_s12_r11 : rowOK node1 (6, 0) (5, 0) ([] : List TChild) = true := by decide +kernel

theorem node1_s12_r12 : rowOK node1 (6, 0) (6, 0) ([] : List TChild) = true := by decide +kernel

theorem node1_s12 : sliceOK node1 (6, 0) ([] : List TChild) = true :=
  slice_of_rows node1 6 ([] : List TChild) 6 6 6 8 8 rfl
    (by rw [show rowsOf 6 6 = [(0, 6), (0, 5), (0, 4), (0, 3), (0, 2), (0, 1), (0, 0), (1, 0), (2, 0), (3, 0), (4, 0), (5, 0), (6, 0)] from rfl]; simp only [List.all_cons, List.all_nil, Bool.and_true, node1_s12_r0, node1_s12_r1, node1_s12_r2, node1_s12_r3, node1_s12_r4, node1_s12_r5, node1_s12_r6, node1_s12_r7, node1_s12_r8, node1_s12_r9, node1_s12_r10, node1_s12_r11, node1_s12_r12])
    (by decide +kernel)

end Gen6.Top
