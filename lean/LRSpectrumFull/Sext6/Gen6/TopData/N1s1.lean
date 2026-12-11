import LRSpectrumFull.Sext6.Gen6.TopData.N1d
import LRSpectrumFull.Sext6.Gen6.TopAsm6

namespace Gen6.Top

set_option Elab.async false

theorem node1_s4 : sliceOK node1 (0, 2) ([] : List TChild) = true := by decide +kernel

theorem node1_s5 : sliceOK node1 (0, 1) ([] : List TChild) = true := by decide +kernel

theorem node1_s6_r6 : rowOK node1 (0, 0) (0, 0) node1g6 = true := by decide +kernel

theorem node1_s6_r7 : rowOK node1 (0, 0) (1, 0) node1g6 = true := by decide +kernel

theorem node1_s6_r8 : rowOK node1 (0, 0) (2, 0) node1g6 = true := by decide +kernel

theorem node1_s6_r9 : rowOK node1 (0, 0) (3, 0) node1g6 = true := by decide +kernel

theorem node1_s6_r10 : rowOK node1 (0, 0) (4, 0) node1g6 = true := by decide +kernel

theorem node1_s6_r11 : rowOK node1 (0, 0) (5, 0) node1g6 = true := by decide +kernel

theorem node1_s6_r12 : rowOK node1 (0, 0) (6, 0) node1g6 = true := by decide +kernel

theorem node1_s6 : sliceOK node1 (0, 0) node1g6 = true :=
  slice_of_rows node1 0 node1g6 6 6 6 8 8 rfl
    (by rw [show rowsOf 0 6 = [(0, 0), (1, 0), (2, 0), (3, 0), (4, 0), (5, 0), (6, 0)] from rfl]; simp only [List.all_cons, List.all_nil, Bool.and_true, node1_s6_r6, node1_s6_r7, node1_s6_r8, node1_s6_r9, node1_s6_r10, node1_s6_r11, node1_s6_r12])
    (by decide +kernel)

theorem node1_s7_r0 : rowOK node1 (1, 0) (0, 6) node1g7 = true := by decide +kernel

theorem node1_s7_r1 : rowOK node1 (1, 0) (0, 5) node1g7 = true := by decide +kernel

theorem node1_s7_r2 : rowOK node1 (1, 0) (0, 4) node1g7 = true := by decide +kernel

theorem node1_s7_r3 : rowOK node1 (1, 0) (0, 3) node1g7 = true := by decide +kernel

theorem node1_s7_r4 : rowOK node1 (1, 0) (0, 2) node1g7 = true := by decide +kernel

theorem node1_s7_r5 : rowOK node1 (1, 0) (0, 1) node1g7 = true := by decide +kernel

theorem node1_s7_r6 : rowOK node1 (1, 0) (0, 0) node1g7 = true := by decide +kernel

theorem node1_s7_r7 : rowOK node1 (1, 0) (1, 0) node1g7 = true := by decide +kernel

theorem node1_s7_r8 : rowOK node1 (1, 0) (2, 0) node1g7 = true := by decide +kernel

theorem node1_s7_r9 : rowOK node1 (1, 0) (3, 0) node1g7 = true := by decide +kernel

theorem node1_s7_r10 : rowOK node1 (1, 0) (4, 0) node1g7 = true := by decide +kernel

theorem node1_s7_r11 : rowOK node1 (1, 0) (5, 0) node1g7 = true := by decide +kernel

theorem node1_s7_r12 : rowOK node1 (1, 0) (6, 0) node1g7 = true := by decide +kernel

theorem node1_s7 : sliceOK node1 (1, 0) node1g7 = true :=
  slice_of_rows node1 1 node1g7 6 6 6 8 8 rfl
    (by rw [show rowsOf 1 6 = [(0, 6), (0, 5), (0, 4), (0, 3), (0, 2), (0, 1), (0, 0), (1, 0), (2, 0), (3, 0), (4, 0), (5, 0), (6, 0)] from rfl]; simp only [List.all_cons, List.all_nil, Bool.and_true, node1_s7_r0, node1_s7_r1, node1_s7_r2, node1_s7_r3, node1_s7_r4, node1_s7_r5, node1_s7_r6, node1_s7_r7, node1_s7_r8, node1_s7_r9, node1_s7_r10, node1_s7_r11, node1_s7_r12])
    (by decide +kernel)

end Gen6.Top
