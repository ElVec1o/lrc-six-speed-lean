import LRSpectrumFull.Sext6.Gen6.TopData.N30d
import LRSpectrumFull.Sext6.Gen6.TopAsm6

namespace Gen6.Top

set_option Elab.async false

theorem node30_s0 : sliceOK node30 (0, 3) ([] : List TChild) = true := by decide +kernel

theorem node30_s1 : sliceOK node30 (0, 2) ([] : List TChild) = true := by decide +kernel

theorem node30_s2 : sliceOK node30 (0, 1) ([] : List TChild) = true := by decide +kernel

theorem node30_s3_r3 : rowOK node30 (0, 0) (0, 0) node30g3 = true := by decide +kernel

theorem node30_s3_r4 : rowOK node30 (0, 0) (1, 0) node30g3 = true := by decide +kernel

theorem node30_s3_r5 : rowOK node30 (0, 0) (2, 0) node30g3 = true := by decide +kernel

theorem node30_s3_r6 : rowOK node30 (0, 0) (3, 0) node30g3 = true := by decide +kernel

theorem node30_s3 : sliceOK node30 (0, 0) node30g3 = true :=
  slice_of_rows node30 0 node30g3 3 3 3 5 11 rfl
    (by rw [show rowsOf 0 3 = [(0, 0), (1, 0), (2, 0), (3, 0)] from rfl]; simp only [List.all_cons, List.all_nil, Bool.and_true, node30_s3_r3, node30_s3_r4, node30_s3_r5, node30_s3_r6])
    (by decide +kernel)

theorem node30_s4_r0 : rowOK node30 (1, 0) (0, 3) node30g4 = true := by decide +kernel

theorem node30_s4_r1 : rowOK node30 (1, 0) (0, 2) node30g4 = true := by decide +kernel

theorem node30_s4_r2 : rowOK node30 (1, 0) (0, 1) node30g4 = true := by decide +kernel

theorem node30_s4_r3 : rowOK node30 (1, 0) (0, 0) node30g4 = true := by decide +kernel

theorem node30_s4_r4 : rowOK node30 (1, 0) (1, 0) node30g4 = true := by decide +kernel

theorem node30_s4_r5 : rowOK node30 (1, 0) (2, 0) node30g4 = true := by decide +kernel

theorem node30_s4_r6 : rowOK node30 (1, 0) (3, 0) node30g4 = true := by decide +kernel

theorem node30_s4 : sliceOK node30 (1, 0) node30g4 = true :=
  slice_of_rows node30 1 node30g4 3 3 3 5 11 rfl
    (by rw [show rowsOf 1 3 = [(0, 3), (0, 2), (0, 1), (0, 0), (1, 0), (2, 0), (3, 0)] from rfl]; simp only [List.all_cons, List.all_nil, Bool.and_true, node30_s4_r0, node30_s4_r1, node30_s4_r2, node30_s4_r3, node30_s4_r4, node30_s4_r5, node30_s4_r6])
    (by decide +kernel)

theorem node30_s5_r0 : rowOK node30 (2, 0) (0, 3) node30g5 = true := by decide +kernel

theorem node30_s5_r1 : rowOK node30 (2, 0) (0, 2) node30g5 = true := by decide +kernel

theorem node30_s5_r2 : rowOK node30 (2, 0) (0, 1) node30g5 = true := by decide +kernel

theorem node30_s5_r3 : rowOK node30 (2, 0) (0, 0) node30g5 = true := by decide +kernel

theorem node30_s5_r4 : rowOK node30 (2, 0) (1, 0) node30g5 = true := by decide +kernel

theorem node30_s5_r5 : rowOK node30 (2, 0) (2, 0) node30g5 = true := by decide +kernel

theorem node30_s5_r6 : rowOK node30 (2, 0) (3, 0) node30g5 = true := by decide +kernel

theorem node30_s5 : sliceOK node30 (2, 0) node30g5 = true :=
  slice_of_rows node30 2 node30g5 3 3 3 5 11 rfl
    (by rw [show rowsOf 2 3 = [(0, 3), (0, 2), (0, 1), (0, 0), (1, 0), (2, 0), (3, 0)] from rfl]; simp only [List.all_cons, List.all_nil, Bool.and_true, node30_s5_r0, node30_s5_r1, node30_s5_r2, node30_s5_r3, node30_s5_r4, node30_s5_r5, node30_s5_r6])
    (by decide +kernel)

theorem node30_s6_r0 : rowOK node30 (3, 0) (0, 3) ([] : List TChild) = true := by decide +kernel

theorem node30_s6_r1 : rowOK node30 (3, 0) (0, 2) ([] : List TChild) = true := by decide +kernel

theorem node30_s6_r2 : rowOK node30 (3, 0) (0, 1) ([] : List TChild) = true := by decide +kernel

theorem node30_s6_r3 : rowOK node30 (3, 0) (0, 0) ([] : List TChild) = true := by decide +kernel

theorem node30_s6_r4 : rowOK node30 (3, 0) (1, 0) ([] : List TChild) = true := by decide +kernel

theorem node30_s6_r5 : rowOK node30 (3, 0) (2, 0) ([] : List TChild) = true := by decide +kernel

theorem node30_s6_r6 : rowOK node30 (3, 0) (3, 0) ([] : List TChild) = true := by decide +kernel

theorem node30_s6 : sliceOK node30 (3, 0) ([] : List TChild) = true :=
  slice_of_rows node30 3 ([] : List TChild) 3 3 3 5 11 rfl
    (by rw [show rowsOf 3 3 = [(0, 3), (0, 2), (0, 1), (0, 0), (1, 0), (2, 0), (3, 0)] from rfl]; simp only [List.all_cons, List.all_nil, Bool.and_true, node30_s6_r0, node30_s6_r1, node30_s6_r2, node30_s6_r3, node30_s6_r4, node30_s6_r5, node30_s6_r6])
    (by decide +kernel)

end Gen6.Top
