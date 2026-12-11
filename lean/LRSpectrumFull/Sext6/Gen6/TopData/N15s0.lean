import LRSpectrumFull.Sext6.Gen6.TopData.N15d
import LRSpectrumFull.Sext6.Gen6.TopAsm6

namespace Gen6.Top

set_option Elab.async false

theorem node15_s0 : sliceOK node15 (0, 3) ([] : List TChild) = true := by decide +kernel

theorem node15_s1 : sliceOK node15 (0, 2) ([] : List TChild) = true := by decide +kernel

theorem node15_s2 : sliceOK node15 (0, 1) ([] : List TChild) = true := by decide +kernel

theorem node15_s3_r5 : rowOK node15 (0, 0) (0, 0) node15g3 = true := by decide +kernel

theorem node15_s3_r6 : rowOK node15 (0, 0) (1, 0) node15g3 = true := by decide +kernel

theorem node15_s3_r7 : rowOK node15 (0, 0) (2, 0) node15g3 = true := by decide +kernel

theorem node15_s3_r8 : rowOK node15 (0, 0) (3, 0) node15g3 = true := by decide +kernel

theorem node15_s3_r9 : rowOK node15 (0, 0) (4, 0) node15g3 = true := by decide +kernel

theorem node15_s3_r10 : rowOK node15 (0, 0) (5, 0) node15g3 = true := by decide +kernel

theorem node15_s3 : sliceOK node15 (0, 0) node15g3 = true :=
  slice_of_rows node15 0 node15g3 3 5 5 5 6 rfl
    (by rw [show rowsOf 0 5 = [(0, 0), (1, 0), (2, 0), (3, 0), (4, 0), (5, 0)] from rfl]; simp only [List.all_cons, List.all_nil, Bool.and_true, node15_s3_r5, node15_s3_r6, node15_s3_r7, node15_s3_r8, node15_s3_r9, node15_s3_r10])
    (by decide +kernel)

theorem node15_s4_r0 : rowOK node15 (1, 0) (0, 5) node15g4 = true := by decide +kernel

theorem node15_s4_r1 : rowOK node15 (1, 0) (0, 4) node15g4 = true := by decide +kernel

theorem node15_s4_r2 : rowOK node15 (1, 0) (0, 3) node15g4 = true := by decide +kernel

theorem node15_s4_r3 : rowOK node15 (1, 0) (0, 2) node15g4 = true := by decide +kernel

theorem node15_s4_r4 : rowOK node15 (1, 0) (0, 1) node15g4 = true := by decide +kernel

theorem node15_s4_r5 : rowOK node15 (1, 0) (0, 0) node15g4 = true := by decide +kernel

theorem node15_s4_r6 : rowOK node15 (1, 0) (1, 0) node15g4 = true := by decide +kernel

theorem node15_s4_r7 : rowOK node15 (1, 0) (2, 0) node15g4 = true := by decide +kernel

theorem node15_s4_r8 : rowOK node15 (1, 0) (3, 0) node15g4 = true := by decide +kernel

theorem node15_s4_r9 : rowOK node15 (1, 0) (4, 0) node15g4 = true := by decide +kernel

theorem node15_s4_r10 : rowOK node15 (1, 0) (5, 0) node15g4 = true := by decide +kernel

theorem node15_s4 : sliceOK node15 (1, 0) node15g4 = true :=
  slice_of_rows node15 1 node15g4 3 5 5 5 6 rfl
    (by rw [show rowsOf 1 5 = [(0, 5), (0, 4), (0, 3), (0, 2), (0, 1), (0, 0), (1, 0), (2, 0), (3, 0), (4, 0), (5, 0)] from rfl]; simp only [List.all_cons, List.all_nil, Bool.and_true, node15_s4_r0, node15_s4_r1, node15_s4_r2, node15_s4_r3, node15_s4_r4, node15_s4_r5, node15_s4_r6, node15_s4_r7, node15_s4_r8, node15_s4_r9, node15_s4_r10])
    (by decide +kernel)

theorem node15_s5_r0 : rowOK node15 (2, 0) (0, 5) node15g5 = true := by decide +kernel

theorem node15_s5_r1 : rowOK node15 (2, 0) (0, 4) node15g5 = true := by decide +kernel

theorem node15_s5_r2 : rowOK node15 (2, 0) (0, 3) node15g5 = true := by decide +kernel

theorem node15_s5_r3 : rowOK node15 (2, 0) (0, 2) node15g5 = true := by decide +kernel

theorem node15_s5_r4 : rowOK node15 (2, 0) (0, 1) node15g5 = true := by decide +kernel

theorem node15_s5_r5 : rowOK node15 (2, 0) (0, 0) node15g5 = true := by decide +kernel

theorem node15_s5_r6 : rowOK node15 (2, 0) (1, 0) node15g5 = true := by decide +kernel

theorem node15_s5_r7 : rowOK node15 (2, 0) (2, 0) node15g5 = true := by decide +kernel

theorem node15_s5_r8 : rowOK node15 (2, 0) (3, 0) node15g5 = true := by decide +kernel

theorem node15_s5_r9 : rowOK node15 (2, 0) (4, 0) node15g5 = true := by decide +kernel

theorem node15_s5_r10 : rowOK node15 (2, 0) (5, 0) node15g5 = true := by decide +kernel

theorem node15_s5 : sliceOK node15 (2, 0) node15g5 = true :=
  slice_of_rows node15 2 node15g5 3 5 5 5 6 rfl
    (by rw [show rowsOf 2 5 = [(0, 5), (0, 4), (0, 3), (0, 2), (0, 1), (0, 0), (1, 0), (2, 0), (3, 0), (4, 0), (5, 0)] from rfl]; simp only [List.all_cons, List.all_nil, Bool.and_true, node15_s5_r0, node15_s5_r1, node15_s5_r2, node15_s5_r3, node15_s5_r4, node15_s5_r5, node15_s5_r6, node15_s5_r7, node15_s5_r8, node15_s5_r9, node15_s5_r10])
    (by decide +kernel)

theorem node15_s6_r0 : rowOK node15 (3, 0) (0, 5) node15g6 = true := by decide +kernel

theorem node15_s6_r1 : rowOK node15 (3, 0) (0, 4) node15g6 = true := by decide +kernel

theorem node15_s6_r2 : rowOK node15 (3, 0) (0, 3) node15g6 = true := by decide +kernel

theorem node15_s6_r3 : rowOK node15 (3, 0) (0, 2) node15g6 = true := by decide +kernel

theorem node15_s6_r4 : rowOK node15 (3, 0) (0, 1) node15g6 = true := by decide +kernel

theorem node15_s6_r5 : rowOK node15 (3, 0) (0, 0) node15g6 = true := by decide +kernel

theorem node15_s6_r6 : rowOK node15 (3, 0) (1, 0) node15g6 = true := by decide +kernel

theorem node15_s6_r7 : rowOK node15 (3, 0) (2, 0) node15g6 = true := by decide +kernel

theorem node15_s6_r8 : rowOK node15 (3, 0) (3, 0) node15g6 = true := by decide +kernel

theorem node15_s6_r9 : rowOK node15 (3, 0) (4, 0) node15g6 = true := by decide +kernel

theorem node15_s6_r10 : rowOK node15 (3, 0) (5, 0) node15g6 = true := by decide +kernel

theorem node15_s6 : sliceOK node15 (3, 0) node15g6 = true :=
  slice_of_rows node15 3 node15g6 3 5 5 5 6 rfl
    (by rw [show rowsOf 3 5 = [(0, 5), (0, 4), (0, 3), (0, 2), (0, 1), (0, 0), (1, 0), (2, 0), (3, 0), (4, 0), (5, 0)] from rfl]; simp only [List.all_cons, List.all_nil, Bool.and_true, node15_s6_r0, node15_s6_r1, node15_s6_r2, node15_s6_r3, node15_s6_r4, node15_s6_r5, node15_s6_r6, node15_s6_r7, node15_s6_r8, node15_s6_r9, node15_s6_r10])
    (by decide +kernel)

end Gen6.Top
