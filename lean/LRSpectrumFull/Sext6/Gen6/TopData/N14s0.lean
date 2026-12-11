import LRSpectrumFull.Sext6.Gen6.TopData.N14d
import LRSpectrumFull.Sext6.Gen6.TopAsm6

namespace Gen6.Top

set_option Elab.async false

theorem node14_s0 : sliceOK node14 (0, 4) ([] : List TChild) = true := by decide +kernel

theorem node14_s1 : sliceOK node14 (0, 3) ([] : List TChild) = true := by decide +kernel

theorem node14_s2 : sliceOK node14 (0, 2) ([] : List TChild) = true := by decide +kernel

theorem node14_s3 : sliceOK node14 (0, 1) ([] : List TChild) = true := by decide +kernel

theorem node14_s4_r4 : rowOK node14 (0, 0) (0, 0) node14g4 = true := by decide +kernel

theorem node14_s4_r5 : rowOK node14 (0, 0) (1, 0) node14g4 = true := by decide +kernel

theorem node14_s4_r6 : rowOK node14 (0, 0) (2, 0) node14g4 = true := by decide +kernel

theorem node14_s4_r7 : rowOK node14 (0, 0) (3, 0) node14g4 = true := by decide +kernel

theorem node14_s4_r8 : rowOK node14 (0, 0) (4, 0) node14g4 = true := by decide +kernel

theorem node14_s4 : sliceOK node14 (0, 0) node14g4 = true :=
  slice_of_rows node14 0 node14g4 4 4 5 5 9 rfl
    (by rw [show rowsOf 0 4 = [(0, 0), (1, 0), (2, 0), (3, 0), (4, 0)] from rfl]; simp only [List.all_cons, List.all_nil, Bool.and_true, node14_s4_r4, node14_s4_r5, node14_s4_r6, node14_s4_r7, node14_s4_r8])
    (by decide +kernel)

theorem node14_s5_r0 : rowOK node14 (1, 0) (0, 4) node14g5 = true := by decide +kernel

theorem node14_s5_r1 : rowOK node14 (1, 0) (0, 3) node14g5 = true := by decide +kernel

theorem node14_s5_r2 : rowOK node14 (1, 0) (0, 2) node14g5 = true := by decide +kernel

theorem node14_s5_r3 : rowOK node14 (1, 0) (0, 1) node14g5 = true := by decide +kernel

theorem node14_s5_r4 : rowOK node14 (1, 0) (0, 0) node14g5 = true := by decide +kernel

theorem node14_s5_r5 : rowOK node14 (1, 0) (1, 0) node14g5 = true := by decide +kernel

theorem node14_s5_r6 : rowOK node14 (1, 0) (2, 0) node14g5 = true := by decide +kernel

theorem node14_s5_r7 : rowOK node14 (1, 0) (3, 0) node14g5 = true := by decide +kernel

theorem node14_s5_r8 : rowOK node14 (1, 0) (4, 0) node14g5 = true := by decide +kernel

theorem node14_s5 : sliceOK node14 (1, 0) node14g5 = true :=
  slice_of_rows node14 1 node14g5 4 4 5 5 9 rfl
    (by rw [show rowsOf 1 4 = [(0, 4), (0, 3), (0, 2), (0, 1), (0, 0), (1, 0), (2, 0), (3, 0), (4, 0)] from rfl]; simp only [List.all_cons, List.all_nil, Bool.and_true, node14_s5_r0, node14_s5_r1, node14_s5_r2, node14_s5_r3, node14_s5_r4, node14_s5_r5, node14_s5_r6, node14_s5_r7, node14_s5_r8])
    (by decide +kernel)

theorem node14_s6_r0 : rowOK node14 (2, 0) (0, 4) node14g6 = true := by decide +kernel

theorem node14_s6_r1 : rowOK node14 (2, 0) (0, 3) node14g6 = true := by decide +kernel

theorem node14_s6_r2 : rowOK node14 (2, 0) (0, 2) node14g6 = true := by decide +kernel

theorem node14_s6_r3 : rowOK node14 (2, 0) (0, 1) node14g6 = true := by decide +kernel

theorem node14_s6_r4 : rowOK node14 (2, 0) (0, 0) node14g6 = true := by decide +kernel

theorem node14_s6_r5 : rowOK node14 (2, 0) (1, 0) node14g6 = true := by decide +kernel

theorem node14_s6_r6 : rowOK node14 (2, 0) (2, 0) node14g6 = true := by decide +kernel

theorem node14_s6_r7 : rowOK node14 (2, 0) (3, 0) node14g6 = true := by decide +kernel

theorem node14_s6_r8 : rowOK node14 (2, 0) (4, 0) node14g6 = true := by decide +kernel

theorem node14_s6 : sliceOK node14 (2, 0) node14g6 = true :=
  slice_of_rows node14 2 node14g6 4 4 5 5 9 rfl
    (by rw [show rowsOf 2 4 = [(0, 4), (0, 3), (0, 2), (0, 1), (0, 0), (1, 0), (2, 0), (3, 0), (4, 0)] from rfl]; simp only [List.all_cons, List.all_nil, Bool.and_true, node14_s6_r0, node14_s6_r1, node14_s6_r2, node14_s6_r3, node14_s6_r4, node14_s6_r5, node14_s6_r6, node14_s6_r7, node14_s6_r8])
    (by decide +kernel)

theorem node14_s7_r0 : rowOK node14 (3, 0) (0, 4) node14g7 = true := by decide +kernel

theorem node14_s7_r1 : rowOK node14 (3, 0) (0, 3) node14g7 = true := by decide +kernel

theorem node14_s7_r2 : rowOK node14 (3, 0) (0, 2) node14g7 = true := by decide +kernel

theorem node14_s7_r3 : rowOK node14 (3, 0) (0, 1) node14g7 = true := by decide +kernel

theorem node14_s7_r4 : rowOK node14 (3, 0) (0, 0) node14g7 = true := by decide +kernel

theorem node14_s7_r5 : rowOK node14 (3, 0) (1, 0) node14g7 = true := by decide +kernel

theorem node14_s7_r6 : rowOK node14 (3, 0) (2, 0) node14g7 = true := by decide +kernel

theorem node14_s7_r7 : rowOK node14 (3, 0) (3, 0) node14g7 = true := by decide +kernel

theorem node14_s7_r8 : rowOK node14 (3, 0) (4, 0) node14g7 = true := by decide +kernel

theorem node14_s7 : sliceOK node14 (3, 0) node14g7 = true :=
  slice_of_rows node14 3 node14g7 4 4 5 5 9 rfl
    (by rw [show rowsOf 3 4 = [(0, 4), (0, 3), (0, 2), (0, 1), (0, 0), (1, 0), (2, 0), (3, 0), (4, 0)] from rfl]; simp only [List.all_cons, List.all_nil, Bool.and_true, node14_s7_r0, node14_s7_r1, node14_s7_r2, node14_s7_r3, node14_s7_r4, node14_s7_r5, node14_s7_r6, node14_s7_r7, node14_s7_r8])
    (by decide +kernel)

theorem node14_s8_r0 : rowOK node14 (4, 0) (0, 4) node14g8 = true := by decide +kernel

theorem node14_s8_r1 : rowOK node14 (4, 0) (0, 3) node14g8 = true := by decide +kernel

theorem node14_s8_r2 : rowOK node14 (4, 0) (0, 2) node14g8 = true := by decide +kernel

theorem node14_s8_r3 : rowOK node14 (4, 0) (0, 1) node14g8 = true := by decide +kernel

theorem node14_s8_r4 : rowOK node14 (4, 0) (0, 0) node14g8 = true := by decide +kernel

theorem node14_s8_r5 : rowOK node14 (4, 0) (1, 0) node14g8 = true := by decide +kernel

theorem node14_s8_r6 : rowOK node14 (4, 0) (2, 0) node14g8 = true := by decide +kernel

theorem node14_s8_r7 : rowOK node14 (4, 0) (3, 0) node14g8 = true := by decide +kernel

theorem node14_s8_r8 : rowOK node14 (4, 0) (4, 0) node14g8 = true := by decide +kernel

theorem node14_s8 : sliceOK node14 (4, 0) node14g8 = true :=
  slice_of_rows node14 4 node14g8 4 4 5 5 9 rfl
    (by rw [show rowsOf 4 4 = [(0, 4), (0, 3), (0, 2), (0, 1), (0, 0), (1, 0), (2, 0), (3, 0), (4, 0)] from rfl]; simp only [List.all_cons, List.all_nil, Bool.and_true, node14_s8_r0, node14_s8_r1, node14_s8_r2, node14_s8_r3, node14_s8_r4, node14_s8_r5, node14_s8_r6, node14_s8_r7, node14_s8_r8])
    (by decide +kernel)

end Gen6.Top
