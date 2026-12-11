import LRSpectrumFull.Sext6.Gen6.TopData.N17d
import LRSpectrumFull.Sext6.Gen6.TopAsm6

namespace Gen6.Top

set_option Elab.async false

theorem node17_s0 : sliceOK node17 (0, 5) ([] : List TChild) = true := by decide +kernel

theorem node17_s1 : sliceOK node17 (0, 4) ([] : List TChild) = true := by decide +kernel

theorem node17_s2 : sliceOK node17 (0, 3) ([] : List TChild) = true := by decide +kernel

theorem node17_s3 : sliceOK node17 (0, 2) ([] : List TChild) = true := by decide +kernel

theorem node17_s4 : sliceOK node17 (0, 1) ([] : List TChild) = true := by decide +kernel

theorem node17_s5_r5 : rowOK node17 (0, 0) (0, 0) node17g5 = true := by decide +kernel

theorem node17_s5_r6 : rowOK node17 (0, 0) (1, 0) node17g5 = true := by decide +kernel

theorem node17_s5_r7 : rowOK node17 (0, 0) (2, 0) node17g5 = true := by decide +kernel

theorem node17_s5_r8 : rowOK node17 (0, 0) (3, 0) node17g5 = true := by decide +kernel

theorem node17_s5_r9 : rowOK node17 (0, 0) (4, 0) node17g5 = true := by decide +kernel

theorem node17_s5_r10 : rowOK node17 (0, 0) (5, 0) node17g5 = true := by decide +kernel

theorem node17_s5 : sliceOK node17 (0, 0) node17g5 = true :=
  slice_of_rows node17 0 node17g5 5 5 5 4 9 rfl
    (by rw [show rowsOf 0 5 = [(0, 0), (1, 0), (2, 0), (3, 0), (4, 0), (5, 0)] from rfl]; simp only [List.all_cons, List.all_nil, Bool.and_true, node17_s5_r5, node17_s5_r6, node17_s5_r7, node17_s5_r8, node17_s5_r9, node17_s5_r10])
    (by decide +kernel)

theorem node17_s6_r0 : rowOK node17 (1, 0) (0, 5) node17g6 = true := by decide +kernel

theorem node17_s6_r1 : rowOK node17 (1, 0) (0, 4) node17g6 = true := by decide +kernel

theorem node17_s6_r2 : rowOK node17 (1, 0) (0, 3) node17g6 = true := by decide +kernel

theorem node17_s6_r3 : rowOK node17 (1, 0) (0, 2) node17g6 = true := by decide +kernel

theorem node17_s6_r4 : rowOK node17 (1, 0) (0, 1) node17g6 = true := by decide +kernel

theorem node17_s6_r5 : rowOK node17 (1, 0) (0, 0) node17g6 = true := by decide +kernel

theorem node17_s6_r6 : rowOK node17 (1, 0) (1, 0) node17g6 = true := by decide +kernel

theorem node17_s6_r7 : rowOK node17 (1, 0) (2, 0) node17g6 = true := by decide +kernel

theorem node17_s6_r8 : rowOK node17 (1, 0) (3, 0) node17g6 = true := by decide +kernel

theorem node17_s6_r9 : rowOK node17 (1, 0) (4, 0) node17g6 = true := by decide +kernel

theorem node17_s6_r10 : rowOK node17 (1, 0) (5, 0) node17g6 = true := by decide +kernel

theorem node17_s6 : sliceOK node17 (1, 0) node17g6 = true :=
  slice_of_rows node17 1 node17g6 5 5 5 4 9 rfl
    (by rw [show rowsOf 1 5 = [(0, 5), (0, 4), (0, 3), (0, 2), (0, 1), (0, 0), (1, 0), (2, 0), (3, 0), (4, 0), (5, 0)] from rfl]; simp only [List.all_cons, List.all_nil, Bool.and_true, node17_s6_r0, node17_s6_r1, node17_s6_r2, node17_s6_r3, node17_s6_r4, node17_s6_r5, node17_s6_r6, node17_s6_r7, node17_s6_r8, node17_s6_r9, node17_s6_r10])
    (by decide +kernel)

theorem node17_s7_r0 : rowOK node17 (2, 0) (0, 5) node17g7 = true := by decide +kernel

theorem node17_s7_r1 : rowOK node17 (2, 0) (0, 4) node17g7 = true := by decide +kernel

theorem node17_s7_r2 : rowOK node17 (2, 0) (0, 3) node17g7 = true := by decide +kernel

theorem node17_s7_r3 : rowOK node17 (2, 0) (0, 2) node17g7 = true := by decide +kernel

theorem node17_s7_r4 : rowOK node17 (2, 0) (0, 1) node17g7 = true := by decide +kernel

theorem node17_s7_r5 : rowOK node17 (2, 0) (0, 0) node17g7 = true := by decide +kernel

theorem node17_s7_r6 : rowOK node17 (2, 0) (1, 0) node17g7 = true := by decide +kernel

theorem node17_s7_r7 : rowOK node17 (2, 0) (2, 0) node17g7 = true := by decide +kernel

theorem node17_s7_r8 : rowOK node17 (2, 0) (3, 0) node17g7 = true := by decide +kernel

theorem node17_s7_r9 : rowOK node17 (2, 0) (4, 0) node17g7 = true := by decide +kernel

theorem node17_s7_r10 : rowOK node17 (2, 0) (5, 0) node17g7 = true := by decide +kernel

theorem node17_s7 : sliceOK node17 (2, 0) node17g7 = true :=
  slice_of_rows node17 2 node17g7 5 5 5 4 9 rfl
    (by rw [show rowsOf 2 5 = [(0, 5), (0, 4), (0, 3), (0, 2), (0, 1), (0, 0), (1, 0), (2, 0), (3, 0), (4, 0), (5, 0)] from rfl]; simp only [List.all_cons, List.all_nil, Bool.and_true, node17_s7_r0, node17_s7_r1, node17_s7_r2, node17_s7_r3, node17_s7_r4, node17_s7_r5, node17_s7_r6, node17_s7_r7, node17_s7_r8, node17_s7_r9, node17_s7_r10])
    (by decide +kernel)

theorem node17_s8_r0 : rowOK node17 (3, 0) (0, 5) node17g8 = true := by decide +kernel

theorem node17_s8_r1 : rowOK node17 (3, 0) (0, 4) node17g8 = true := by decide +kernel

theorem node17_s8_r2 : rowOK node17 (3, 0) (0, 3) node17g8 = true := by decide +kernel

theorem node17_s8_r3 : rowOK node17 (3, 0) (0, 2) node17g8 = true := by decide +kernel

theorem node17_s8_r4 : rowOK node17 (3, 0) (0, 1) node17g8 = true := by decide +kernel

theorem node17_s8_r5 : rowOK node17 (3, 0) (0, 0) node17g8 = true := by decide +kernel

theorem node17_s8_r6 : rowOK node17 (3, 0) (1, 0) node17g8 = true := by decide +kernel

theorem node17_s8_r7 : rowOK node17 (3, 0) (2, 0) node17g8 = true := by decide +kernel

theorem node17_s8_r8 : rowOK node17 (3, 0) (3, 0) node17g8 = true := by decide +kernel

theorem node17_s8_r9 : rowOK node17 (3, 0) (4, 0) node17g8 = true := by decide +kernel

theorem node17_s8_r10 : rowOK node17 (3, 0) (5, 0) node17g8 = true := by decide +kernel

theorem node17_s8 : sliceOK node17 (3, 0) node17g8 = true :=
  slice_of_rows node17 3 node17g8 5 5 5 4 9 rfl
    (by rw [show rowsOf 3 5 = [(0, 5), (0, 4), (0, 3), (0, 2), (0, 1), (0, 0), (1, 0), (2, 0), (3, 0), (4, 0), (5, 0)] from rfl]; simp only [List.all_cons, List.all_nil, Bool.and_true, node17_s8_r0, node17_s8_r1, node17_s8_r2, node17_s8_r3, node17_s8_r4, node17_s8_r5, node17_s8_r6, node17_s8_r7, node17_s8_r8, node17_s8_r9, node17_s8_r10])
    (by decide +kernel)

end Gen6.Top
