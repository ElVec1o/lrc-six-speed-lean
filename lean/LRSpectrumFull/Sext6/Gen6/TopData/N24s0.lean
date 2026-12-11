import LRSpectrumFull.Sext6.Gen6.TopData.N24d
import LRSpectrumFull.Sext6.Gen6.TopAsm6

namespace Gen6.Top

set_option Elab.async false

theorem node24_s0 : sliceOK node24 (0, 5) ([] : List TChild) = true := by decide +kernel

theorem node24_s1 : sliceOK node24 (0, 4) ([] : List TChild) = true := by decide +kernel

theorem node24_s2 : sliceOK node24 (0, 3) ([] : List TChild) = true := by decide +kernel

theorem node24_s3 : sliceOK node24 (0, 2) ([] : List TChild) = true := by decide +kernel

theorem node24_s4 : sliceOK node24 (0, 1) ([] : List TChild) = true := by decide +kernel

theorem node24_s5_r5 : rowOK node24 (0, 0) (0, 0) node24g5 = true := by decide +kernel

theorem node24_s5_r6 : rowOK node24 (0, 0) (1, 0) node24g5 = true := by decide +kernel

theorem node24_s5_r7 : rowOK node24 (0, 0) (2, 0) node24g5 = true := by decide +kernel

theorem node24_s5_r8 : rowOK node24 (0, 0) (3, 0) node24g5 = true := by decide +kernel

theorem node24_s5_r9 : rowOK node24 (0, 0) (4, 0) node24g5 = true := by decide +kernel

theorem node24_s5_r10 : rowOK node24 (0, 0) (5, 0) node24g5 = true := by decide +kernel

theorem node24_s5 : sliceOK node24 (0, 0) node24g5 = true :=
  slice_of_rows node24 0 node24g5 5 5 5 5 7 rfl
    (by rw [show rowsOf 0 5 = [(0, 0), (1, 0), (2, 0), (3, 0), (4, 0), (5, 0)] from rfl]; simp only [List.all_cons, List.all_nil, Bool.and_true, node24_s5_r5, node24_s5_r6, node24_s5_r7, node24_s5_r8, node24_s5_r9, node24_s5_r10])
    (by decide +kernel)

theorem node24_s6_r0 : rowOK node24 (1, 0) (0, 5) node24g6 = true := by decide +kernel

theorem node24_s6_r1 : rowOK node24 (1, 0) (0, 4) node24g6 = true := by decide +kernel

theorem node24_s6_r2 : rowOK node24 (1, 0) (0, 3) node24g6 = true := by decide +kernel

theorem node24_s6_r3 : rowOK node24 (1, 0) (0, 2) node24g6 = true := by decide +kernel

theorem node24_s6_r4 : rowOK node24 (1, 0) (0, 1) node24g6 = true := by decide +kernel

theorem node24_s6_r5 : rowOK node24 (1, 0) (0, 0) node24g6 = true := by decide +kernel

theorem node24_s6_r6 : rowOK node24 (1, 0) (1, 0) node24g6 = true := by decide +kernel

theorem node24_s6_r7 : rowOK node24 (1, 0) (2, 0) node24g6 = true := by decide +kernel

theorem node24_s6_r8 : rowOK node24 (1, 0) (3, 0) node24g6 = true := by decide +kernel

theorem node24_s6_r9 : rowOK node24 (1, 0) (4, 0) node24g6 = true := by decide +kernel

theorem node24_s6_r10 : rowOK node24 (1, 0) (5, 0) node24g6 = true := by decide +kernel

theorem node24_s6 : sliceOK node24 (1, 0) node24g6 = true :=
  slice_of_rows node24 1 node24g6 5 5 5 5 7 rfl
    (by rw [show rowsOf 1 5 = [(0, 5), (0, 4), (0, 3), (0, 2), (0, 1), (0, 0), (1, 0), (2, 0), (3, 0), (4, 0), (5, 0)] from rfl]; simp only [List.all_cons, List.all_nil, Bool.and_true, node24_s6_r0, node24_s6_r1, node24_s6_r2, node24_s6_r3, node24_s6_r4, node24_s6_r5, node24_s6_r6, node24_s6_r7, node24_s6_r8, node24_s6_r9, node24_s6_r10])
    (by decide +kernel)

theorem node24_s7_r0 : rowOK node24 (2, 0) (0, 5) node24g7 = true := by decide +kernel

theorem node24_s7_r1 : rowOK node24 (2, 0) (0, 4) node24g7 = true := by decide +kernel

theorem node24_s7_r2 : rowOK node24 (2, 0) (0, 3) node24g7 = true := by decide +kernel

theorem node24_s7_r3 : rowOK node24 (2, 0) (0, 2) node24g7 = true := by decide +kernel

theorem node24_s7_r4 : rowOK node24 (2, 0) (0, 1) node24g7 = true := by decide +kernel

theorem node24_s7_r5 : rowOK node24 (2, 0) (0, 0) node24g7 = true := by decide +kernel

theorem node24_s7_r6 : rowOK node24 (2, 0) (1, 0) node24g7 = true := by decide +kernel

theorem node24_s7_r7 : rowOK node24 (2, 0) (2, 0) node24g7 = true := by decide +kernel

theorem node24_s7_r8 : rowOK node24 (2, 0) (3, 0) node24g7 = true := by decide +kernel

theorem node24_s7_r9 : rowOK node24 (2, 0) (4, 0) node24g7 = true := by decide +kernel

theorem node24_s7_r10 : rowOK node24 (2, 0) (5, 0) node24g7 = true := by decide +kernel

theorem node24_s7 : sliceOK node24 (2, 0) node24g7 = true :=
  slice_of_rows node24 2 node24g7 5 5 5 5 7 rfl
    (by rw [show rowsOf 2 5 = [(0, 5), (0, 4), (0, 3), (0, 2), (0, 1), (0, 0), (1, 0), (2, 0), (3, 0), (4, 0), (5, 0)] from rfl]; simp only [List.all_cons, List.all_nil, Bool.and_true, node24_s7_r0, node24_s7_r1, node24_s7_r2, node24_s7_r3, node24_s7_r4, node24_s7_r5, node24_s7_r6, node24_s7_r7, node24_s7_r8, node24_s7_r9, node24_s7_r10])
    (by decide +kernel)

theorem node24_s8_r0 : rowOK node24 (3, 0) (0, 5) node24g8 = true := by decide +kernel

theorem node24_s8_r1 : rowOK node24 (3, 0) (0, 4) node24g8 = true := by decide +kernel

theorem node24_s8_r2 : rowOK node24 (3, 0) (0, 3) node24g8 = true := by decide +kernel

theorem node24_s8_r3 : rowOK node24 (3, 0) (0, 2) node24g8 = true := by decide +kernel

theorem node24_s8_r4 : rowOK node24 (3, 0) (0, 1) node24g8 = true := by decide +kernel

theorem node24_s8_r5 : rowOK node24 (3, 0) (0, 0) node24g8 = true := by decide +kernel

theorem node24_s8_r6 : rowOK node24 (3, 0) (1, 0) node24g8 = true := by decide +kernel

theorem node24_s8_r7 : rowOK node24 (3, 0) (2, 0) node24g8 = true := by decide +kernel

theorem node24_s8_r8 : rowOK node24 (3, 0) (3, 0) node24g8 = true := by decide +kernel

theorem node24_s8_r9 : rowOK node24 (3, 0) (4, 0) node24g8 = true := by decide +kernel

theorem node24_s8_r10 : rowOK node24 (3, 0) (5, 0) node24g8 = true := by decide +kernel

theorem node24_s8 : sliceOK node24 (3, 0) node24g8 = true :=
  slice_of_rows node24 3 node24g8 5 5 5 5 7 rfl
    (by rw [show rowsOf 3 5 = [(0, 5), (0, 4), (0, 3), (0, 2), (0, 1), (0, 0), (1, 0), (2, 0), (3, 0), (4, 0), (5, 0)] from rfl]; simp only [List.all_cons, List.all_nil, Bool.and_true, node24_s8_r0, node24_s8_r1, node24_s8_r2, node24_s8_r3, node24_s8_r4, node24_s8_r5, node24_s8_r6, node24_s8_r7, node24_s8_r8, node24_s8_r9, node24_s8_r10])
    (by decide +kernel)

theorem node24_s9_r0 : rowOK node24 (4, 0) (0, 5) node24g9 = true := by decide +kernel

theorem node24_s9_r1 : rowOK node24 (4, 0) (0, 4) node24g9 = true := by decide +kernel

theorem node24_s9_r2 : rowOK node24 (4, 0) (0, 3) node24g9 = true := by decide +kernel

theorem node24_s9_r3 : rowOK node24 (4, 0) (0, 2) node24g9 = true := by decide +kernel

theorem node24_s9_r4 : rowOK node24 (4, 0) (0, 1) node24g9 = true := by decide +kernel

theorem node24_s9_r5 : rowOK node24 (4, 0) (0, 0) node24g9 = true := by decide +kernel

theorem node24_s9_r6 : rowOK node24 (4, 0) (1, 0) node24g9 = true := by decide +kernel

theorem node24_s9_r7 : rowOK node24 (4, 0) (2, 0) node24g9 = true := by decide +kernel

theorem node24_s9_r8 : rowOK node24 (4, 0) (3, 0) node24g9 = true := by decide +kernel

theorem node24_s9_r9 : rowOK node24 (4, 0) (4, 0) node24g9 = true := by decide +kernel

theorem node24_s9_r10 : rowOK node24 (4, 0) (5, 0) node24g9 = true := by decide +kernel

theorem node24_s9 : sliceOK node24 (4, 0) node24g9 = true :=
  slice_of_rows node24 4 node24g9 5 5 5 5 7 rfl
    (by rw [show rowsOf 4 5 = [(0, 5), (0, 4), (0, 3), (0, 2), (0, 1), (0, 0), (1, 0), (2, 0), (3, 0), (4, 0), (5, 0)] from rfl]; simp only [List.all_cons, List.all_nil, Bool.and_true, node24_s9_r0, node24_s9_r1, node24_s9_r2, node24_s9_r3, node24_s9_r4, node24_s9_r5, node24_s9_r6, node24_s9_r7, node24_s9_r8, node24_s9_r9, node24_s9_r10])
    (by decide +kernel)

end Gen6.Top
