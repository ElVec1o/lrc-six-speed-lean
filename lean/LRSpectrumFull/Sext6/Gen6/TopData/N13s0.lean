import LRSpectrumFull.Sext6.Gen6.TopData.N13d
import LRSpectrumFull.Sext6.Gen6.TopAsm6

namespace Gen6.Top

set_option Elab.async false

theorem node13_s0 : sliceOK node13 (0, 5) ([] : List TChild) = true := by decide +kernel

theorem node13_s1 : sliceOK node13 (0, 4) ([] : List TChild) = true := by decide +kernel

theorem node13_s2 : sliceOK node13 (0, 3) ([] : List TChild) = true := by decide +kernel

theorem node13_s3 : sliceOK node13 (0, 2) ([] : List TChild) = true := by decide +kernel

theorem node13_s4 : sliceOK node13 (0, 1) ([] : List TChild) = true := by decide +kernel

theorem node13_s5_r5 : rowOK node13 (0, 0) (0, 0) node13g5 = true := by decide +kernel

theorem node13_s5_r6 : rowOK node13 (0, 0) (1, 0) node13g5 = true := by decide +kernel

theorem node13_s5_r7 : rowOK node13 (0, 0) (2, 0) node13g5 = true := by decide +kernel

theorem node13_s5_r8 : rowOK node13 (0, 0) (3, 0) node13g5 = true := by decide +kernel

theorem node13_s5_r9 : rowOK node13 (0, 0) (4, 0) node13g5 = true := by decide +kernel

theorem node13_s5_r10 : rowOK node13 (0, 0) (5, 0) node13g5 = true := by decide +kernel

theorem node13_s5 : sliceOK node13 (0, 0) node13g5 = true :=
  slice_of_rows node13 0 node13g5 5 5 5 5 6 rfl
    (by rw [show rowsOf 0 5 = [(0, 0), (1, 0), (2, 0), (3, 0), (4, 0), (5, 0)] from rfl]; simp only [List.all_cons, List.all_nil, Bool.and_true, node13_s5_r5, node13_s5_r6, node13_s5_r7, node13_s5_r8, node13_s5_r9, node13_s5_r10])
    (by decide +kernel)

theorem node13_s6_r0 : rowOK node13 (1, 0) (0, 5) node13g6 = true := by decide +kernel

theorem node13_s6_r1 : rowOK node13 (1, 0) (0, 4) node13g6 = true := by decide +kernel

theorem node13_s6_r2 : rowOK node13 (1, 0) (0, 3) node13g6 = true := by decide +kernel

theorem node13_s6_r3 : rowOK node13 (1, 0) (0, 2) node13g6 = true := by decide +kernel

theorem node13_s6_r4 : rowOK node13 (1, 0) (0, 1) node13g6 = true := by decide +kernel

theorem node13_s6_r5 : rowOK node13 (1, 0) (0, 0) node13g6 = true := by decide +kernel

theorem node13_s6_r6 : rowOK node13 (1, 0) (1, 0) node13g6 = true := by decide +kernel

theorem node13_s6_r7 : rowOK node13 (1, 0) (2, 0) node13g6 = true := by decide +kernel

theorem node13_s6_r8 : rowOK node13 (1, 0) (3, 0) node13g6 = true := by decide +kernel

theorem node13_s6_r9 : rowOK node13 (1, 0) (4, 0) node13g6 = true := by decide +kernel

theorem node13_s6_r10 : rowOK node13 (1, 0) (5, 0) node13g6 = true := by decide +kernel

theorem node13_s6 : sliceOK node13 (1, 0) node13g6 = true :=
  slice_of_rows node13 1 node13g6 5 5 5 5 6 rfl
    (by rw [show rowsOf 1 5 = [(0, 5), (0, 4), (0, 3), (0, 2), (0, 1), (0, 0), (1, 0), (2, 0), (3, 0), (4, 0), (5, 0)] from rfl]; simp only [List.all_cons, List.all_nil, Bool.and_true, node13_s6_r0, node13_s6_r1, node13_s6_r2, node13_s6_r3, node13_s6_r4, node13_s6_r5, node13_s6_r6, node13_s6_r7, node13_s6_r8, node13_s6_r9, node13_s6_r10])
    (by decide +kernel)

theorem node13_s7_r0 : rowOK node13 (2, 0) (0, 5) node13g7 = true := by decide +kernel

theorem node13_s7_r1 : rowOK node13 (2, 0) (0, 4) node13g7 = true := by decide +kernel

theorem node13_s7_r2 : rowOK node13 (2, 0) (0, 3) node13g7 = true := by decide +kernel

theorem node13_s7_r3 : rowOK node13 (2, 0) (0, 2) node13g7 = true := by decide +kernel

theorem node13_s7_r4 : rowOK node13 (2, 0) (0, 1) node13g7 = true := by decide +kernel

theorem node13_s7_r5 : rowOK node13 (2, 0) (0, 0) node13g7 = true := by decide +kernel

theorem node13_s7_r6 : rowOK node13 (2, 0) (1, 0) node13g7 = true := by decide +kernel

theorem node13_s7_r7 : rowOK node13 (2, 0) (2, 0) node13g7 = true := by decide +kernel

theorem node13_s7_r8 : rowOK node13 (2, 0) (3, 0) node13g7 = true := by decide +kernel

theorem node13_s7_r9 : rowOK node13 (2, 0) (4, 0) node13g7 = true := by decide +kernel

theorem node13_s7_r10 : rowOK node13 (2, 0) (5, 0) node13g7 = true := by decide +kernel

theorem node13_s7 : sliceOK node13 (2, 0) node13g7 = true :=
  slice_of_rows node13 2 node13g7 5 5 5 5 6 rfl
    (by rw [show rowsOf 2 5 = [(0, 5), (0, 4), (0, 3), (0, 2), (0, 1), (0, 0), (1, 0), (2, 0), (3, 0), (4, 0), (5, 0)] from rfl]; simp only [List.all_cons, List.all_nil, Bool.and_true, node13_s7_r0, node13_s7_r1, node13_s7_r2, node13_s7_r3, node13_s7_r4, node13_s7_r5, node13_s7_r6, node13_s7_r7, node13_s7_r8, node13_s7_r9, node13_s7_r10])
    (by decide +kernel)

theorem node13_s8_r0 : rowOK node13 (3, 0) (0, 5) node13g8 = true := by decide +kernel

theorem node13_s8_r1 : rowOK node13 (3, 0) (0, 4) node13g8 = true := by decide +kernel

theorem node13_s8_r2 : rowOK node13 (3, 0) (0, 3) node13g8 = true := by decide +kernel

theorem node13_s8_r3 : rowOK node13 (3, 0) (0, 2) node13g8 = true := by decide +kernel

theorem node13_s8_r4 : rowOK node13 (3, 0) (0, 1) node13g8 = true := by decide +kernel

theorem node13_s8_r5 : rowOK node13 (3, 0) (0, 0) node13g8 = true := by decide +kernel

theorem node13_s8_r6 : rowOK node13 (3, 0) (1, 0) node13g8 = true := by decide +kernel

theorem node13_s8_r7 : rowOK node13 (3, 0) (2, 0) node13g8 = true := by decide +kernel

theorem node13_s8_r8 : rowOK node13 (3, 0) (3, 0) node13g8 = true := by decide +kernel

theorem node13_s8_r9 : rowOK node13 (3, 0) (4, 0) node13g8 = true := by decide +kernel

theorem node13_s8_r10 : rowOK node13 (3, 0) (5, 0) node13g8 = true := by decide +kernel

theorem node13_s8 : sliceOK node13 (3, 0) node13g8 = true :=
  slice_of_rows node13 3 node13g8 5 5 5 5 6 rfl
    (by rw [show rowsOf 3 5 = [(0, 5), (0, 4), (0, 3), (0, 2), (0, 1), (0, 0), (1, 0), (2, 0), (3, 0), (4, 0), (5, 0)] from rfl]; simp only [List.all_cons, List.all_nil, Bool.and_true, node13_s8_r0, node13_s8_r1, node13_s8_r2, node13_s8_r3, node13_s8_r4, node13_s8_r5, node13_s8_r6, node13_s8_r7, node13_s8_r8, node13_s8_r9, node13_s8_r10])
    (by decide +kernel)

theorem node13_s9_r0 : rowOK node13 (4, 0) (0, 5) node13g9 = true := by decide +kernel

theorem node13_s9_r1 : rowOK node13 (4, 0) (0, 4) node13g9 = true := by decide +kernel

theorem node13_s9_r2 : rowOK node13 (4, 0) (0, 3) node13g9 = true := by decide +kernel

theorem node13_s9_r3 : rowOK node13 (4, 0) (0, 2) node13g9 = true := by decide +kernel

theorem node13_s9_r4 : rowOK node13 (4, 0) (0, 1) node13g9 = true := by decide +kernel

theorem node13_s9_r5 : rowOK node13 (4, 0) (0, 0) node13g9 = true := by decide +kernel

theorem node13_s9_r6 : rowOK node13 (4, 0) (1, 0) node13g9 = true := by decide +kernel

theorem node13_s9_r7 : rowOK node13 (4, 0) (2, 0) node13g9 = true := by decide +kernel

theorem node13_s9_r8 : rowOK node13 (4, 0) (3, 0) node13g9 = true := by decide +kernel

theorem node13_s9_r9 : rowOK node13 (4, 0) (4, 0) node13g9 = true := by decide +kernel

theorem node13_s9_r10 : rowOK node13 (4, 0) (5, 0) node13g9 = true := by decide +kernel

theorem node13_s9 : sliceOK node13 (4, 0) node13g9 = true :=
  slice_of_rows node13 4 node13g9 5 5 5 5 6 rfl
    (by rw [show rowsOf 4 5 = [(0, 5), (0, 4), (0, 3), (0, 2), (0, 1), (0, 0), (1, 0), (2, 0), (3, 0), (4, 0), (5, 0)] from rfl]; simp only [List.all_cons, List.all_nil, Bool.and_true, node13_s9_r0, node13_s9_r1, node13_s9_r2, node13_s9_r3, node13_s9_r4, node13_s9_r5, node13_s9_r6, node13_s9_r7, node13_s9_r8, node13_s9_r9, node13_s9_r10])
    (by decide +kernel)

theorem node13_s10_r0 : rowOK node13 (5, 0) (0, 5) ([] : List TChild) = true := by decide +kernel

theorem node13_s10_r1 : rowOK node13 (5, 0) (0, 4) ([] : List TChild) = true := by decide +kernel

theorem node13_s10_r2 : rowOK node13 (5, 0) (0, 3) ([] : List TChild) = true := by decide +kernel

theorem node13_s10_r3 : rowOK node13 (5, 0) (0, 2) ([] : List TChild) = true := by decide +kernel

theorem node13_s10_r4 : rowOK node13 (5, 0) (0, 1) ([] : List TChild) = true := by decide +kernel

theorem node13_s10_r5 : rowOK node13 (5, 0) (0, 0) ([] : List TChild) = true := by decide +kernel

theorem node13_s10_r6 : rowOK node13 (5, 0) (1, 0) ([] : List TChild) = true := by decide +kernel

theorem node13_s10_r7 : rowOK node13 (5, 0) (2, 0) ([] : List TChild) = true := by decide +kernel

theorem node13_s10_r8 : rowOK node13 (5, 0) (3, 0) ([] : List TChild) = true := by decide +kernel

theorem node13_s10_r9 : rowOK node13 (5, 0) (4, 0) ([] : List TChild) = true := by decide +kernel

theorem node13_s10_r10 : rowOK node13 (5, 0) (5, 0) ([] : List TChild) = true := by decide +kernel

theorem node13_s10 : sliceOK node13 (5, 0) ([] : List TChild) = true :=
  slice_of_rows node13 5 ([] : List TChild) 5 5 5 5 6 rfl
    (by rw [show rowsOf 5 5 = [(0, 5), (0, 4), (0, 3), (0, 2), (0, 1), (0, 0), (1, 0), (2, 0), (3, 0), (4, 0), (5, 0)] from rfl]; simp only [List.all_cons, List.all_nil, Bool.and_true, node13_s10_r0, node13_s10_r1, node13_s10_r2, node13_s10_r3, node13_s10_r4, node13_s10_r5, node13_s10_r6, node13_s10_r7, node13_s10_r8, node13_s10_r9, node13_s10_r10])
    (by decide +kernel)

end Gen6.Top
