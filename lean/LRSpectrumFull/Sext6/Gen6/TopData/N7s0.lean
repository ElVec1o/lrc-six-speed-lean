import LRSpectrumFull.Sext6.Gen6.TopData.N7d
import LRSpectrumFull.Sext6.Gen6.TopAsm6

namespace Gen6.Top

set_option Elab.async false

theorem node7_s0 : sliceOK node7 (0, 4) ([] : List TChild) = true := by decide +kernel

theorem node7_s1 : sliceOK node7 (0, 3) ([] : List TChild) = true := by decide +kernel

theorem node7_s2 : sliceOK node7 (0, 2) ([] : List TChild) = true := by decide +kernel

theorem node7_s3 : sliceOK node7 (0, 1) ([] : List TChild) = true := by decide +kernel

theorem node7_s4_r4 : rowOK node7 (0, 0) (0, 0) node7g4 = true := by decide +kernel

theorem node7_s4_r5 : rowOK node7 (0, 0) (1, 0) node7g4 = true := by decide +kernel

theorem node7_s4_r6 : rowOK node7 (0, 0) (2, 0) node7g4 = true := by decide +kernel

theorem node7_s4_r7 : rowOK node7 (0, 0) (3, 0) node7g4 = true := by decide +kernel

theorem node7_s4_r8 : rowOK node7 (0, 0) (4, 0) node7g4 = true := by decide +kernel

theorem node7_s4 : sliceOK node7 (0, 0) node7g4 = true :=
  slice_of_rows node7 0 node7g4 4 4 6 6 7 rfl
    (by rw [show rowsOf 0 4 = [(0, 0), (1, 0), (2, 0), (3, 0), (4, 0)] from rfl]; simp only [List.all_cons, List.all_nil, Bool.and_true, node7_s4_r4, node7_s4_r5, node7_s4_r6, node7_s4_r7, node7_s4_r8])
    (by decide +kernel)

theorem node7_s5_r0 : rowOK node7 (1, 0) (0, 4) node7g5 = true := by decide +kernel

theorem node7_s5_r1 : rowOK node7 (1, 0) (0, 3) node7g5 = true := by decide +kernel

theorem node7_s5_r2 : rowOK node7 (1, 0) (0, 2) node7g5 = true := by decide +kernel

theorem node7_s5_r3 : rowOK node7 (1, 0) (0, 1) node7g5 = true := by decide +kernel

theorem node7_s5_r4 : rowOK node7 (1, 0) (0, 0) node7g5 = true := by decide +kernel

theorem node7_s5_r5 : rowOK node7 (1, 0) (1, 0) node7g5 = true := by decide +kernel

theorem node7_s5_r6 : rowOK node7 (1, 0) (2, 0) node7g5 = true := by decide +kernel

theorem node7_s5_r7 : rowOK node7 (1, 0) (3, 0) node7g5 = true := by decide +kernel

theorem node7_s5_r8 : rowOK node7 (1, 0) (4, 0) node7g5 = true := by decide +kernel

theorem node7_s5 : sliceOK node7 (1, 0) node7g5 = true :=
  slice_of_rows node7 1 node7g5 4 4 6 6 7 rfl
    (by rw [show rowsOf 1 4 = [(0, 4), (0, 3), (0, 2), (0, 1), (0, 0), (1, 0), (2, 0), (3, 0), (4, 0)] from rfl]; simp only [List.all_cons, List.all_nil, Bool.and_true, node7_s5_r0, node7_s5_r1, node7_s5_r2, node7_s5_r3, node7_s5_r4, node7_s5_r5, node7_s5_r6, node7_s5_r7, node7_s5_r8])
    (by decide +kernel)

theorem node7_s6_r0 : rowOK node7 (2, 0) (0, 4) node7g6 = true := by decide +kernel

theorem node7_s6_r1 : rowOK node7 (2, 0) (0, 3) node7g6 = true := by decide +kernel

theorem node7_s6_r2 : rowOK node7 (2, 0) (0, 2) node7g6 = true := by decide +kernel

theorem node7_s6_r3 : rowOK node7 (2, 0) (0, 1) node7g6 = true := by decide +kernel

theorem node7_s6_r4 : rowOK node7 (2, 0) (0, 0) node7g6 = true := by decide +kernel

theorem node7_s6_r5 : rowOK node7 (2, 0) (1, 0) node7g6 = true := by decide +kernel

theorem node7_s6_r6 : rowOK node7 (2, 0) (2, 0) node7g6 = true := by decide +kernel

theorem node7_s6_r7 : rowOK node7 (2, 0) (3, 0) node7g6 = true := by decide +kernel

theorem node7_s6_r8 : rowOK node7 (2, 0) (4, 0) node7g6 = true := by decide +kernel

theorem node7_s6 : sliceOK node7 (2, 0) node7g6 = true :=
  slice_of_rows node7 2 node7g6 4 4 6 6 7 rfl
    (by rw [show rowsOf 2 4 = [(0, 4), (0, 3), (0, 2), (0, 1), (0, 0), (1, 0), (2, 0), (3, 0), (4, 0)] from rfl]; simp only [List.all_cons, List.all_nil, Bool.and_true, node7_s6_r0, node7_s6_r1, node7_s6_r2, node7_s6_r3, node7_s6_r4, node7_s6_r5, node7_s6_r6, node7_s6_r7, node7_s6_r8])
    (by decide +kernel)

theorem node7_s7_r0 : rowOK node7 (3, 0) (0, 4) node7g7 = true := by decide +kernel

theorem node7_s7_r1 : rowOK node7 (3, 0) (0, 3) node7g7 = true := by decide +kernel

theorem node7_s7_r2 : rowOK node7 (3, 0) (0, 2) node7g7 = true := by decide +kernel

theorem node7_s7_r3 : rowOK node7 (3, 0) (0, 1) node7g7 = true := by decide +kernel

theorem node7_s7_r4 : rowOK node7 (3, 0) (0, 0) node7g7 = true := by decide +kernel

theorem node7_s7_r5 : rowOK node7 (3, 0) (1, 0) node7g7 = true := by decide +kernel

theorem node7_s7_r6 : rowOK node7 (3, 0) (2, 0) node7g7 = true := by decide +kernel

theorem node7_s7_r7 : rowOK node7 (3, 0) (3, 0) node7g7 = true := by decide +kernel

theorem node7_s7_r8 : rowOK node7 (3, 0) (4, 0) node7g7 = true := by decide +kernel

theorem node7_s7 : sliceOK node7 (3, 0) node7g7 = true :=
  slice_of_rows node7 3 node7g7 4 4 6 6 7 rfl
    (by rw [show rowsOf 3 4 = [(0, 4), (0, 3), (0, 2), (0, 1), (0, 0), (1, 0), (2, 0), (3, 0), (4, 0)] from rfl]; simp only [List.all_cons, List.all_nil, Bool.and_true, node7_s7_r0, node7_s7_r1, node7_s7_r2, node7_s7_r3, node7_s7_r4, node7_s7_r5, node7_s7_r6, node7_s7_r7, node7_s7_r8])
    (by decide +kernel)

end Gen6.Top
