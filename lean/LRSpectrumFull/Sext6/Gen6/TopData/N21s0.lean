import LRSpectrumFull.Sext6.Gen6.TopData.N21d
import LRSpectrumFull.Sext6.Gen6.TopAsm6

namespace Gen6.Top

set_option Elab.async false

theorem node21_s0 : sliceOK node21 (0, 3) ([] : List TChild) = true := by decide +kernel

theorem node21_s1 : sliceOK node21 (0, 2) ([] : List TChild) = true := by decide +kernel

theorem node21_s2 : sliceOK node21 (0, 1) ([] : List TChild) = true := by decide +kernel

theorem node21_s3_r3 : rowOK node21 (0, 0) (0, 0) node21g3 = true := by decide +kernel

theorem node21_s3_r4 : rowOK node21 (0, 0) (1, 0) node21g3 = true := by decide +kernel

theorem node21_s3_r5 : rowOK node21 (0, 0) (2, 0) node21g3 = true := by decide +kernel

theorem node21_s3_r6 : rowOK node21 (0, 0) (3, 0) node21g3 = true := by decide +kernel

theorem node21_s3 : sliceOK node21 (0, 0) node21g3 = true :=
  slice_of_rows node21 0 node21g3 3 3 3 5 9 rfl
    (by rw [show rowsOf 0 3 = [(0, 0), (1, 0), (2, 0), (3, 0)] from rfl]; simp only [List.all_cons, List.all_nil, Bool.and_true, node21_s3_r3, node21_s3_r4, node21_s3_r5, node21_s3_r6])
    (by decide +kernel)

theorem node21_s4_r0 : rowOK node21 (1, 0) (0, 3) node21g4 = true := by decide +kernel

theorem node21_s4_r1 : rowOK node21 (1, 0) (0, 2) node21g4 = true := by decide +kernel

theorem node21_s4_r2 : rowOK node21 (1, 0) (0, 1) node21g4 = true := by decide +kernel

theorem node21_s4_r3 : rowOK node21 (1, 0) (0, 0) node21g4 = true := by decide +kernel

theorem node21_s4_r4 : rowOK node21 (1, 0) (1, 0) node21g4 = true := by decide +kernel

theorem node21_s4_r5 : rowOK node21 (1, 0) (2, 0) node21g4 = true := by decide +kernel

theorem node21_s4_r6 : rowOK node21 (1, 0) (3, 0) node21g4 = true := by decide +kernel

theorem node21_s4 : sliceOK node21 (1, 0) node21g4 = true :=
  slice_of_rows node21 1 node21g4 3 3 3 5 9 rfl
    (by rw [show rowsOf 1 3 = [(0, 3), (0, 2), (0, 1), (0, 0), (1, 0), (2, 0), (3, 0)] from rfl]; simp only [List.all_cons, List.all_nil, Bool.and_true, node21_s4_r0, node21_s4_r1, node21_s4_r2, node21_s4_r3, node21_s4_r4, node21_s4_r5, node21_s4_r6])
    (by decide +kernel)

theorem node21_s5_r0 : rowOK node21 (2, 0) (0, 3) node21g5 = true := by decide +kernel

theorem node21_s5_r1 : rowOK node21 (2, 0) (0, 2) node21g5 = true := by decide +kernel

theorem node21_s5_r2 : rowOK node21 (2, 0) (0, 1) node21g5 = true := by decide +kernel

theorem node21_s5_r3 : rowOK node21 (2, 0) (0, 0) node21g5 = true := by decide +kernel

theorem node21_s5_r4 : rowOK node21 (2, 0) (1, 0) node21g5 = true := by decide +kernel

theorem node21_s5_r5 : rowOK node21 (2, 0) (2, 0) node21g5 = true := by decide +kernel

theorem node21_s5_r6 : rowOK node21 (2, 0) (3, 0) node21g5 = true := by decide +kernel

theorem node21_s5 : sliceOK node21 (2, 0) node21g5 = true :=
  slice_of_rows node21 2 node21g5 3 3 3 5 9 rfl
    (by rw [show rowsOf 2 3 = [(0, 3), (0, 2), (0, 1), (0, 0), (1, 0), (2, 0), (3, 0)] from rfl]; simp only [List.all_cons, List.all_nil, Bool.and_true, node21_s5_r0, node21_s5_r1, node21_s5_r2, node21_s5_r3, node21_s5_r4, node21_s5_r5, node21_s5_r6])
    (by decide +kernel)

theorem node21_s6_r0 : rowOK node21 (3, 0) (0, 3) node21g6 = true := by decide +kernel

theorem node21_s6_r1 : rowOK node21 (3, 0) (0, 2) node21g6 = true := by decide +kernel

theorem node21_s6_r2 : rowOK node21 (3, 0) (0, 1) node21g6 = true := by decide +kernel

theorem node21_s6_r3 : rowOK node21 (3, 0) (0, 0) node21g6 = true := by decide +kernel

theorem node21_s6_r4 : rowOK node21 (3, 0) (1, 0) node21g6 = true := by decide +kernel

theorem node21_s6_r5 : rowOK node21 (3, 0) (2, 0) node21g6 = true := by decide +kernel

theorem node21_s6_r6 : rowOK node21 (3, 0) (3, 0) node21g6 = true := by decide +kernel

theorem node21_s6 : sliceOK node21 (3, 0) node21g6 = true :=
  slice_of_rows node21 3 node21g6 3 3 3 5 9 rfl
    (by rw [show rowsOf 3 3 = [(0, 3), (0, 2), (0, 1), (0, 0), (1, 0), (2, 0), (3, 0)] from rfl]; simp only [List.all_cons, List.all_nil, Bool.and_true, node21_s6_r0, node21_s6_r1, node21_s6_r2, node21_s6_r3, node21_s6_r4, node21_s6_r5, node21_s6_r6])
    (by decide +kernel)

end Gen6.Top
