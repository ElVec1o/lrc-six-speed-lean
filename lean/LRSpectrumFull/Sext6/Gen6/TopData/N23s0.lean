import LRSpectrumFull.Sext6.Gen6.TopData.N23d
import LRSpectrumFull.Sext6.Gen6.TopAsm6

namespace Gen6.Top

set_option Elab.async false

theorem node23_s0 : sliceOK node23 (0, 5) ([] : List TChild) = true := by decide +kernel

theorem node23_s1 : sliceOK node23 (0, 4) ([] : List TChild) = true := by decide +kernel

theorem node23_s2 : sliceOK node23 (0, 3) ([] : List TChild) = true := by decide +kernel

theorem node23_s3 : sliceOK node23 (0, 2) ([] : List TChild) = true := by decide +kernel

theorem node23_s4 : sliceOK node23 (0, 1) ([] : List TChild) = true := by decide +kernel

theorem node23_s5_r5 : rowOK node23 (0, 0) (0, 0) node23g5 = true := by decide +kernel

theorem node23_s5_r6 : rowOK node23 (0, 0) (1, 0) node23g5 = true := by decide +kernel

theorem node23_s5_r7 : rowOK node23 (0, 0) (2, 0) node23g5 = true := by decide +kernel

theorem node23_s5_r8 : rowOK node23 (0, 0) (3, 0) node23g5 = true := by decide +kernel

theorem node23_s5_r9 : rowOK node23 (0, 0) (4, 0) node23g5 = true := by decide +kernel

theorem node23_s5_r10 : rowOK node23 (0, 0) (5, 0) node23g5 = true := by decide +kernel

theorem node23_s5 : sliceOK node23 (0, 0) node23g5 = true :=
  slice_of_rows node23 0 node23g5 5 5 5 3 7 rfl
    (by rw [show rowsOf 0 5 = [(0, 0), (1, 0), (2, 0), (3, 0), (4, 0), (5, 0)] from rfl]; simp only [List.all_cons, List.all_nil, Bool.and_true, node23_s5_r5, node23_s5_r6, node23_s5_r7, node23_s5_r8, node23_s5_r9, node23_s5_r10])
    (by decide +kernel)

theorem node23_s6_r0 : rowOK node23 (1, 0) (0, 5) node23g6 = true := by decide +kernel

theorem node23_s6_r1 : rowOK node23 (1, 0) (0, 4) node23g6 = true := by decide +kernel

theorem node23_s6_r2 : rowOK node23 (1, 0) (0, 3) node23g6 = true := by decide +kernel

theorem node23_s6_r3 : rowOK node23 (1, 0) (0, 2) node23g6 = true := by decide +kernel

theorem node23_s6_r4 : rowOK node23 (1, 0) (0, 1) node23g6 = true := by decide +kernel

theorem node23_s6_r5 : rowOK node23 (1, 0) (0, 0) node23g6 = true := by decide +kernel

theorem node23_s6_r6 : rowOK node23 (1, 0) (1, 0) node23g6 = true := by decide +kernel

theorem node23_s6_r7 : rowOK node23 (1, 0) (2, 0) node23g6 = true := by decide +kernel

theorem node23_s6_r8 : rowOK node23 (1, 0) (3, 0) node23g6 = true := by decide +kernel

theorem node23_s6_r9 : rowOK node23 (1, 0) (4, 0) node23g6 = true := by decide +kernel

theorem node23_s6_r10 : rowOK node23 (1, 0) (5, 0) node23g6 = true := by decide +kernel

theorem node23_s6 : sliceOK node23 (1, 0) node23g6 = true :=
  slice_of_rows node23 1 node23g6 5 5 5 3 7 rfl
    (by rw [show rowsOf 1 5 = [(0, 5), (0, 4), (0, 3), (0, 2), (0, 1), (0, 0), (1, 0), (2, 0), (3, 0), (4, 0), (5, 0)] from rfl]; simp only [List.all_cons, List.all_nil, Bool.and_true, node23_s6_r0, node23_s6_r1, node23_s6_r2, node23_s6_r3, node23_s6_r4, node23_s6_r5, node23_s6_r6, node23_s6_r7, node23_s6_r8, node23_s6_r9, node23_s6_r10])
    (by decide +kernel)

theorem node23_s7_r0 : rowOK node23 (2, 0) (0, 5) node23g7 = true := by decide +kernel

theorem node23_s7_r1 : rowOK node23 (2, 0) (0, 4) node23g7 = true := by decide +kernel

theorem node23_s7_r2 : rowOK node23 (2, 0) (0, 3) node23g7 = true := by decide +kernel

theorem node23_s7_r3 : rowOK node23 (2, 0) (0, 2) node23g7 = true := by decide +kernel

theorem node23_s7_r4 : rowOK node23 (2, 0) (0, 1) node23g7 = true := by decide +kernel

theorem node23_s7_r5 : rowOK node23 (2, 0) (0, 0) node23g7 = true := by decide +kernel

theorem node23_s7_r6 : rowOK node23 (2, 0) (1, 0) node23g7 = true := by decide +kernel

theorem node23_s7_r7 : rowOK node23 (2, 0) (2, 0) node23g7 = true := by decide +kernel

theorem node23_s7_r8 : rowOK node23 (2, 0) (3, 0) node23g7 = true := by decide +kernel

theorem node23_s7_r9 : rowOK node23 (2, 0) (4, 0) node23g7 = true := by decide +kernel

theorem node23_s7_r10 : rowOK node23 (2, 0) (5, 0) node23g7 = true := by decide +kernel

theorem node23_s7 : sliceOK node23 (2, 0) node23g7 = true :=
  slice_of_rows node23 2 node23g7 5 5 5 3 7 rfl
    (by rw [show rowsOf 2 5 = [(0, 5), (0, 4), (0, 3), (0, 2), (0, 1), (0, 0), (1, 0), (2, 0), (3, 0), (4, 0), (5, 0)] from rfl]; simp only [List.all_cons, List.all_nil, Bool.and_true, node23_s7_r0, node23_s7_r1, node23_s7_r2, node23_s7_r3, node23_s7_r4, node23_s7_r5, node23_s7_r6, node23_s7_r7, node23_s7_r8, node23_s7_r9, node23_s7_r10])
    (by decide +kernel)

theorem node23_s8_r0 : rowOK node23 (3, 0) (0, 5) node23g8 = true := by decide +kernel

theorem node23_s8_r1 : rowOK node23 (3, 0) (0, 4) node23g8 = true := by decide +kernel

theorem node23_s8_r2 : rowOK node23 (3, 0) (0, 3) node23g8 = true := by decide +kernel

theorem node23_s8_r3 : rowOK node23 (3, 0) (0, 2) node23g8 = true := by decide +kernel

theorem node23_s8_r4 : rowOK node23 (3, 0) (0, 1) node23g8 = true := by decide +kernel

theorem node23_s8_r5 : rowOK node23 (3, 0) (0, 0) node23g8 = true := by decide +kernel

theorem node23_s8_r6 : rowOK node23 (3, 0) (1, 0) node23g8 = true := by decide +kernel

theorem node23_s8_r7 : rowOK node23 (3, 0) (2, 0) node23g8 = true := by decide +kernel

theorem node23_s8_r8 : rowOK node23 (3, 0) (3, 0) node23g8 = true := by decide +kernel

theorem node23_s8_r9 : rowOK node23 (3, 0) (4, 0) node23g8 = true := by decide +kernel

theorem node23_s8_r10 : rowOK node23 (3, 0) (5, 0) node23g8 = true := by decide +kernel

theorem node23_s8 : sliceOK node23 (3, 0) node23g8 = true :=
  slice_of_rows node23 3 node23g8 5 5 5 3 7 rfl
    (by rw [show rowsOf 3 5 = [(0, 5), (0, 4), (0, 3), (0, 2), (0, 1), (0, 0), (1, 0), (2, 0), (3, 0), (4, 0), (5, 0)] from rfl]; simp only [List.all_cons, List.all_nil, Bool.and_true, node23_s8_r0, node23_s8_r1, node23_s8_r2, node23_s8_r3, node23_s8_r4, node23_s8_r5, node23_s8_r6, node23_s8_r7, node23_s8_r8, node23_s8_r9, node23_s8_r10])
    (by decide +kernel)

theorem node23_s9_r0 : rowOK node23 (4, 0) (0, 5) node23g9 = true := by decide +kernel

theorem node23_s9_r1 : rowOK node23 (4, 0) (0, 4) node23g9 = true := by decide +kernel

theorem node23_s9_r2 : rowOK node23 (4, 0) (0, 3) node23g9 = true := by decide +kernel

theorem node23_s9_r3 : rowOK node23 (4, 0) (0, 2) node23g9 = true := by decide +kernel

theorem node23_s9_r4 : rowOK node23 (4, 0) (0, 1) node23g9 = true := by decide +kernel

theorem node23_s9_r5 : rowOK node23 (4, 0) (0, 0) node23g9 = true := by decide +kernel

theorem node23_s9_r6 : rowOK node23 (4, 0) (1, 0) node23g9 = true := by decide +kernel

theorem node23_s9_r7 : rowOK node23 (4, 0) (2, 0) node23g9 = true := by decide +kernel

theorem node23_s9_r8 : rowOK node23 (4, 0) (3, 0) node23g9 = true := by decide +kernel

theorem node23_s9_r9 : rowOK node23 (4, 0) (4, 0) node23g9 = true := by decide +kernel

theorem node23_s9_r10 : rowOK node23 (4, 0) (5, 0) node23g9 = true := by decide +kernel

theorem node23_s9 : sliceOK node23 (4, 0) node23g9 = true :=
  slice_of_rows node23 4 node23g9 5 5 5 3 7 rfl
    (by rw [show rowsOf 4 5 = [(0, 5), (0, 4), (0, 3), (0, 2), (0, 1), (0, 0), (1, 0), (2, 0), (3, 0), (4, 0), (5, 0)] from rfl]; simp only [List.all_cons, List.all_nil, Bool.and_true, node23_s9_r0, node23_s9_r1, node23_s9_r2, node23_s9_r3, node23_s9_r4, node23_s9_r5, node23_s9_r6, node23_s9_r7, node23_s9_r8, node23_s9_r9, node23_s9_r10])
    (by decide +kernel)

theorem node23_s10_r0 : rowOK node23 (5, 0) (0, 5) node23g10 = true := by decide +kernel

theorem node23_s10_r1 : rowOK node23 (5, 0) (0, 4) node23g10 = true := by decide +kernel

theorem node23_s10_r2 : rowOK node23 (5, 0) (0, 3) node23g10 = true := by decide +kernel

theorem node23_s10_r3 : rowOK node23 (5, 0) (0, 2) node23g10 = true := by decide +kernel

theorem node23_s10_r4 : rowOK node23 (5, 0) (0, 1) node23g10 = true := by decide +kernel

theorem node23_s10_r5 : rowOK node23 (5, 0) (0, 0) node23g10 = true := by decide +kernel

theorem node23_s10_r6 : rowOK node23 (5, 0) (1, 0) node23g10 = true := by decide +kernel

theorem node23_s10_r7 : rowOK node23 (5, 0) (2, 0) node23g10 = true := by decide +kernel

theorem node23_s10_r8 : rowOK node23 (5, 0) (3, 0) node23g10 = true := by decide +kernel

theorem node23_s10_r9 : rowOK node23 (5, 0) (4, 0) node23g10 = true := by decide +kernel

theorem node23_s10_r10 : rowOK node23 (5, 0) (5, 0) node23g10 = true := by decide +kernel

theorem node23_s10 : sliceOK node23 (5, 0) node23g10 = true :=
  slice_of_rows node23 5 node23g10 5 5 5 3 7 rfl
    (by rw [show rowsOf 5 5 = [(0, 5), (0, 4), (0, 3), (0, 2), (0, 1), (0, 0), (1, 0), (2, 0), (3, 0), (4, 0), (5, 0)] from rfl]; simp only [List.all_cons, List.all_nil, Bool.and_true, node23_s10_r0, node23_s10_r1, node23_s10_r2, node23_s10_r3, node23_s10_r4, node23_s10_r5, node23_s10_r6, node23_s10_r7, node23_s10_r8, node23_s10_r9, node23_s10_r10])
    (by decide +kernel)

end Gen6.Top
