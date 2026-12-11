import LRSpectrumFull.Sext6.Gen6.TopData.N10d
import LRSpectrumFull.Sext6.Gen6.TopAsm6

namespace Gen6.Top

set_option Elab.async false

theorem node10_s0 : sliceOK node10 (0, 4) ([] : List TChild) = true := by decide +kernel

theorem node10_s1 : sliceOK node10 (0, 3) ([] : List TChild) = true := by decide +kernel

theorem node10_s2 : sliceOK node10 (0, 2) ([] : List TChild) = true := by decide +kernel

theorem node10_s3 : sliceOK node10 (0, 1) ([] : List TChild) = true := by decide +kernel

theorem node10_s4_r4 : rowOK node10 (0, 0) (0, 0) node10g4 = true := by decide +kernel

theorem node10_s4_r5 : rowOK node10 (0, 0) (1, 0) node10g4 = true := by decide +kernel

theorem node10_s4_r6 : rowOK node10 (0, 0) (2, 0) node10g4 = true := by decide +kernel

theorem node10_s4_r7 : rowOK node10 (0, 0) (3, 0) node10g4 = true := by decide +kernel

theorem node10_s4_r8 : rowOK node10 (0, 0) (4, 0) node10g4 = true := by decide +kernel

theorem node10_s4 : sliceOK node10 (0, 0) node10g4 = true :=
  slice_of_rows node10 0 node10g4 4 4 4 6 9 rfl
    (by rw [show rowsOf 0 4 = [(0, 0), (1, 0), (2, 0), (3, 0), (4, 0)] from rfl]; simp only [List.all_cons, List.all_nil, Bool.and_true, node10_s4_r4, node10_s4_r5, node10_s4_r6, node10_s4_r7, node10_s4_r8])
    (by decide +kernel)

theorem node10_s5_r0 : rowOK node10 (1, 0) (0, 4) node10g5 = true := by decide +kernel

theorem node10_s5_r1 : rowOK node10 (1, 0) (0, 3) node10g5 = true := by decide +kernel

theorem node10_s5_r2 : rowOK node10 (1, 0) (0, 2) node10g5 = true := by decide +kernel

theorem node10_s5_r3 : rowOK node10 (1, 0) (0, 1) node10g5 = true := by decide +kernel

theorem node10_s5_r4 : rowOK node10 (1, 0) (0, 0) node10g5 = true := by decide +kernel

theorem node10_s5_r5 : rowOK node10 (1, 0) (1, 0) node10g5 = true := by decide +kernel

theorem node10_s5_r6 : rowOK node10 (1, 0) (2, 0) node10g5 = true := by decide +kernel

theorem node10_s5_r7 : rowOK node10 (1, 0) (3, 0) node10g5 = true := by decide +kernel

theorem node10_s5_r8 : rowOK node10 (1, 0) (4, 0) node10g5 = true := by decide +kernel

theorem node10_s5 : sliceOK node10 (1, 0) node10g5 = true :=
  slice_of_rows node10 1 node10g5 4 4 4 6 9 rfl
    (by rw [show rowsOf 1 4 = [(0, 4), (0, 3), (0, 2), (0, 1), (0, 0), (1, 0), (2, 0), (3, 0), (4, 0)] from rfl]; simp only [List.all_cons, List.all_nil, Bool.and_true, node10_s5_r0, node10_s5_r1, node10_s5_r2, node10_s5_r3, node10_s5_r4, node10_s5_r5, node10_s5_r6, node10_s5_r7, node10_s5_r8])
    (by decide +kernel)

theorem node10_s6_r0 : rowOK node10 (2, 0) (0, 4) node10g6 = true := by decide +kernel

theorem node10_s6_r1 : rowOK node10 (2, 0) (0, 3) node10g6 = true := by decide +kernel

theorem node10_s6_r2 : rowOK node10 (2, 0) (0, 2) node10g6 = true := by decide +kernel

theorem node10_s6_r3 : rowOK node10 (2, 0) (0, 1) node10g6 = true := by decide +kernel

theorem node10_s6_r4 : rowOK node10 (2, 0) (0, 0) node10g6 = true := by decide +kernel

theorem node10_s6_r5 : rowOK node10 (2, 0) (1, 0) node10g6 = true := by decide +kernel

theorem node10_s6_r6 : rowOK node10 (2, 0) (2, 0) node10g6 = true := by decide +kernel

theorem node10_s6_r7 : rowOK node10 (2, 0) (3, 0) node10g6 = true := by decide +kernel

theorem node10_s6_r8 : rowOK node10 (2, 0) (4, 0) node10g6 = true := by decide +kernel

theorem node10_s6 : sliceOK node10 (2, 0) node10g6 = true :=
  slice_of_rows node10 2 node10g6 4 4 4 6 9 rfl
    (by rw [show rowsOf 2 4 = [(0, 4), (0, 3), (0, 2), (0, 1), (0, 0), (1, 0), (2, 0), (3, 0), (4, 0)] from rfl]; simp only [List.all_cons, List.all_nil, Bool.and_true, node10_s6_r0, node10_s6_r1, node10_s6_r2, node10_s6_r3, node10_s6_r4, node10_s6_r5, node10_s6_r6, node10_s6_r7, node10_s6_r8])
    (by decide +kernel)

theorem node10_s7_r0 : rowOK node10 (3, 0) (0, 4) node10g7 = true := by decide +kernel

theorem node10_s7_r1 : rowOK node10 (3, 0) (0, 3) node10g7 = true := by decide +kernel

theorem node10_s7_r2 : rowOK node10 (3, 0) (0, 2) node10g7 = true := by decide +kernel

theorem node10_s7_r3 : rowOK node10 (3, 0) (0, 1) node10g7 = true := by decide +kernel

theorem node10_s7_r4 : rowOK node10 (3, 0) (0, 0) node10g7 = true := by decide +kernel

theorem node10_s7_r5 : rowOK node10 (3, 0) (1, 0) node10g7 = true := by decide +kernel

theorem node10_s7_r6 : rowOK node10 (3, 0) (2, 0) node10g7 = true := by decide +kernel

theorem node10_s7_r7 : rowOK node10 (3, 0) (3, 0) node10g7 = true := by decide +kernel

theorem node10_s7_r8 : rowOK node10 (3, 0) (4, 0) node10g7 = true := by decide +kernel

theorem node10_s7 : sliceOK node10 (3, 0) node10g7 = true :=
  slice_of_rows node10 3 node10g7 4 4 4 6 9 rfl
    (by rw [show rowsOf 3 4 = [(0, 4), (0, 3), (0, 2), (0, 1), (0, 0), (1, 0), (2, 0), (3, 0), (4, 0)] from rfl]; simp only [List.all_cons, List.all_nil, Bool.and_true, node10_s7_r0, node10_s7_r1, node10_s7_r2, node10_s7_r3, node10_s7_r4, node10_s7_r5, node10_s7_r6, node10_s7_r7, node10_s7_r8])
    (by decide +kernel)

theorem node10_s8_r0 : rowOK node10 (4, 0) (0, 4) node10g8 = true := by decide +kernel

theorem node10_s8_r1 : rowOK node10 (4, 0) (0, 3) node10g8 = true := by decide +kernel

theorem node10_s8_r2 : rowOK node10 (4, 0) (0, 2) node10g8 = true := by decide +kernel

theorem node10_s8_r3 : rowOK node10 (4, 0) (0, 1) node10g8 = true := by decide +kernel

theorem node10_s8_r4 : rowOK node10 (4, 0) (0, 0) node10g8 = true := by decide +kernel

theorem node10_s8_r5 : rowOK node10 (4, 0) (1, 0) node10g8 = true := by decide +kernel

theorem node10_s8_r6 : rowOK node10 (4, 0) (2, 0) node10g8 = true := by decide +kernel

theorem node10_s8_r7 : rowOK node10 (4, 0) (3, 0) node10g8 = true := by decide +kernel

theorem node10_s8_r8 : rowOK node10 (4, 0) (4, 0) node10g8 = true := by decide +kernel

theorem node10_s8 : sliceOK node10 (4, 0) node10g8 = true :=
  slice_of_rows node10 4 node10g8 4 4 4 6 9 rfl
    (by rw [show rowsOf 4 4 = [(0, 4), (0, 3), (0, 2), (0, 1), (0, 0), (1, 0), (2, 0), (3, 0), (4, 0)] from rfl]; simp only [List.all_cons, List.all_nil, Bool.and_true, node10_s8_r0, node10_s8_r1, node10_s8_r2, node10_s8_r3, node10_s8_r4, node10_s8_r5, node10_s8_r6, node10_s8_r7, node10_s8_r8])
    (by decide +kernel)

end Gen6.Top
