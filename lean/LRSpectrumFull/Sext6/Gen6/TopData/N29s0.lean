import LRSpectrumFull.Sext6.Gen6.TopData.N29d
import LRSpectrumFull.Sext6.Gen6.TopAsm6

namespace Gen6.Top

set_option Elab.async false

theorem node29_s0 : sliceOK node29 (0, 5) ([] : List TChild) = true := by decide +kernel

theorem node29_s1 : sliceOK node29 (0, 4) ([] : List TChild) = true := by decide +kernel

theorem node29_s2 : sliceOK node29 (0, 3) ([] : List TChild) = true := by decide +kernel

theorem node29_s3 : sliceOK node29 (0, 2) ([] : List TChild) = true := by decide +kernel

theorem node29_s4 : sliceOK node29 (0, 1) ([] : List TChild) = true := by decide +kernel

theorem node29_s5_r5 : rowOK node29 (0, 0) (0, 0) node29g5 = true := by decide +kernel

theorem node29_s5_r6 : rowOK node29 (0, 0) (1, 0) node29g5 = true := by decide +kernel

theorem node29_s5_r7 : rowOK node29 (0, 0) (2, 0) node29g5 = true := by decide +kernel

theorem node29_s5_r8 : rowOK node29 (0, 0) (3, 0) node29g5 = true := by decide +kernel

theorem node29_s5_r9 : rowOK node29 (0, 0) (4, 0) node29g5 = true := by decide +kernel

theorem node29_s5_r10 : rowOK node29 (0, 0) (5, 0) node29g5 = true := by decide +kernel

theorem node29_s5 : sliceOK node29 (0, 0) node29g5 = true :=
  slice_of_rows node29 0 node29g5 5 5 5 6 6 rfl
    (by rw [show rowsOf 0 5 = [(0, 0), (1, 0), (2, 0), (3, 0), (4, 0), (5, 0)] from rfl]; simp only [List.all_cons, List.all_nil, Bool.and_true, node29_s5_r5, node29_s5_r6, node29_s5_r7, node29_s5_r8, node29_s5_r9, node29_s5_r10])
    (by decide +kernel)

theorem node29_s6_r0 : rowOK node29 (1, 0) (0, 5) node29g6 = true := by decide +kernel

theorem node29_s6_r1 : rowOK node29 (1, 0) (0, 4) node29g6 = true := by decide +kernel

theorem node29_s6_r2 : rowOK node29 (1, 0) (0, 3) node29g6 = true := by decide +kernel

theorem node29_s6_r3 : rowOK node29 (1, 0) (0, 2) node29g6 = true := by decide +kernel

theorem node29_s6_r4 : rowOK node29 (1, 0) (0, 1) node29g6 = true := by decide +kernel

theorem node29_s6_r5 : rowOK node29 (1, 0) (0, 0) node29g6 = true := by decide +kernel

theorem node29_s6_r6 : rowOK node29 (1, 0) (1, 0) node29g6 = true := by decide +kernel

theorem node29_s6_r7 : rowOK node29 (1, 0) (2, 0) node29g6 = true := by decide +kernel

theorem node29_s6_r8 : rowOK node29 (1, 0) (3, 0) node29g6 = true := by decide +kernel

theorem node29_s6_r9 : rowOK node29 (1, 0) (4, 0) node29g6 = true := by decide +kernel

theorem node29_s6_r10 : rowOK node29 (1, 0) (5, 0) node29g6 = true := by decide +kernel

theorem node29_s6 : sliceOK node29 (1, 0) node29g6 = true :=
  slice_of_rows node29 1 node29g6 5 5 5 6 6 rfl
    (by rw [show rowsOf 1 5 = [(0, 5), (0, 4), (0, 3), (0, 2), (0, 1), (0, 0), (1, 0), (2, 0), (3, 0), (4, 0), (5, 0)] from rfl]; simp only [List.all_cons, List.all_nil, Bool.and_true, node29_s6_r0, node29_s6_r1, node29_s6_r2, node29_s6_r3, node29_s6_r4, node29_s6_r5, node29_s6_r6, node29_s6_r7, node29_s6_r8, node29_s6_r9, node29_s6_r10])
    (by decide +kernel)

theorem node29_s7_r0 : rowOK node29 (2, 0) (0, 5) node29g7 = true := by decide +kernel

theorem node29_s7_r1 : rowOK node29 (2, 0) (0, 4) node29g7 = true := by decide +kernel

theorem node29_s7_r2 : rowOK node29 (2, 0) (0, 3) node29g7 = true := by decide +kernel

theorem node29_s7_r3 : rowOK node29 (2, 0) (0, 2) node29g7 = true := by decide +kernel

theorem node29_s7_r4 : rowOK node29 (2, 0) (0, 1) node29g7 = true := by decide +kernel

theorem node29_s7_r5 : rowOK node29 (2, 0) (0, 0) node29g7 = true := by decide +kernel

theorem node29_s7_r6 : rowOK node29 (2, 0) (1, 0) node29g7 = true := by decide +kernel

theorem node29_s7_r7 : rowOK node29 (2, 0) (2, 0) node29g7 = true := by decide +kernel

theorem node29_s7_r8 : rowOK node29 (2, 0) (3, 0) node29g7 = true := by decide +kernel

theorem node29_s7_r9 : rowOK node29 (2, 0) (4, 0) node29g7 = true := by decide +kernel

theorem node29_s7_r10 : rowOK node29 (2, 0) (5, 0) node29g7 = true := by decide +kernel

theorem node29_s7 : sliceOK node29 (2, 0) node29g7 = true :=
  slice_of_rows node29 2 node29g7 5 5 5 6 6 rfl
    (by rw [show rowsOf 2 5 = [(0, 5), (0, 4), (0, 3), (0, 2), (0, 1), (0, 0), (1, 0), (2, 0), (3, 0), (4, 0), (5, 0)] from rfl]; simp only [List.all_cons, List.all_nil, Bool.and_true, node29_s7_r0, node29_s7_r1, node29_s7_r2, node29_s7_r3, node29_s7_r4, node29_s7_r5, node29_s7_r6, node29_s7_r7, node29_s7_r8, node29_s7_r9, node29_s7_r10])
    (by decide +kernel)

theorem node29_s8_r0 : rowOK node29 (3, 0) (0, 5) node29g8 = true := by decide +kernel

theorem node29_s8_r1 : rowOK node29 (3, 0) (0, 4) node29g8 = true := by decide +kernel

theorem node29_s8_r2 : rowOK node29 (3, 0) (0, 3) node29g8 = true := by decide +kernel

theorem node29_s8_r3 : rowOK node29 (3, 0) (0, 2) node29g8 = true := by decide +kernel

theorem node29_s8_r4 : rowOK node29 (3, 0) (0, 1) node29g8 = true := by decide +kernel

theorem node29_s8_r5 : rowOK node29 (3, 0) (0, 0) node29g8 = true := by decide +kernel

theorem node29_s8_r6 : rowOK node29 (3, 0) (1, 0) node29g8 = true := by decide +kernel

theorem node29_s8_r7 : rowOK node29 (3, 0) (2, 0) node29g8 = true := by decide +kernel

theorem node29_s8_r8 : rowOK node29 (3, 0) (3, 0) node29g8 = true := by decide +kernel

theorem node29_s8_r9 : rowOK node29 (3, 0) (4, 0) node29g8 = true := by decide +kernel

theorem node29_s8_r10 : rowOK node29 (3, 0) (5, 0) node29g8 = true := by decide +kernel

theorem node29_s8 : sliceOK node29 (3, 0) node29g8 = true :=
  slice_of_rows node29 3 node29g8 5 5 5 6 6 rfl
    (by rw [show rowsOf 3 5 = [(0, 5), (0, 4), (0, 3), (0, 2), (0, 1), (0, 0), (1, 0), (2, 0), (3, 0), (4, 0), (5, 0)] from rfl]; simp only [List.all_cons, List.all_nil, Bool.and_true, node29_s8_r0, node29_s8_r1, node29_s8_r2, node29_s8_r3, node29_s8_r4, node29_s8_r5, node29_s8_r6, node29_s8_r7, node29_s8_r8, node29_s8_r9, node29_s8_r10])
    (by decide +kernel)

end Gen6.Top
