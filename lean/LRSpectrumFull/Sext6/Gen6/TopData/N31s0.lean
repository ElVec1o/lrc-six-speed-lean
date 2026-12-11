import LRSpectrumFull.Sext6.Gen6.TopData.N31d
import LRSpectrumFull.Sext6.Gen6.TopAsm6

namespace Gen6.Top

set_option Elab.async false

theorem node31_s0 : sliceOK node31 (0, 3) ([] : List TChild) = true := by decide +kernel

theorem node31_s1 : sliceOK node31 (0, 2) ([] : List TChild) = true := by decide +kernel

theorem node31_s2 : sliceOK node31 (0, 1) ([] : List TChild) = true := by decide +kernel

theorem node31_s3_r3 : rowOK node31 (0, 0) (0, 0) node31g3 = true := by decide +kernel

theorem node31_s3_r4 : rowOK node31 (0, 0) (1, 0) node31g3 = true := by decide +kernel

theorem node31_s3_r5 : rowOK node31 (0, 0) (2, 0) node31g3 = true := by decide +kernel

theorem node31_s3_r6 : rowOK node31 (0, 0) (3, 0) node31g3 = true := by decide +kernel

theorem node31_s3 : sliceOK node31 (0, 0) node31g3 = true :=
  slice_of_rows node31 0 node31g3 3 3 5 6 7 rfl
    (by rw [show rowsOf 0 3 = [(0, 0), (1, 0), (2, 0), (3, 0)] from rfl]; simp only [List.all_cons, List.all_nil, Bool.and_true, node31_s3_r3, node31_s3_r4, node31_s3_r5, node31_s3_r6])
    (by decide +kernel)

theorem node31_s4_r0 : rowOK node31 (1, 0) (0, 3) node31g4 = true := by decide +kernel

theorem node31_s4_r1 : rowOK node31 (1, 0) (0, 2) node31g4 = true := by decide +kernel

theorem node31_s4_r2 : rowOK node31 (1, 0) (0, 1) node31g4 = true := by decide +kernel

theorem node31_s4_r3 : rowOK node31 (1, 0) (0, 0) node31g4 = true := by decide +kernel

theorem node31_s4_r4 : rowOK node31 (1, 0) (1, 0) node31g4 = true := by decide +kernel

theorem node31_s4_r5 : rowOK node31 (1, 0) (2, 0) node31g4 = true := by decide +kernel

theorem node31_s4_r6 : rowOK node31 (1, 0) (3, 0) node31g4 = true := by decide +kernel

theorem node31_s4 : sliceOK node31 (1, 0) node31g4 = true :=
  slice_of_rows node31 1 node31g4 3 3 5 6 7 rfl
    (by rw [show rowsOf 1 3 = [(0, 3), (0, 2), (0, 1), (0, 0), (1, 0), (2, 0), (3, 0)] from rfl]; simp only [List.all_cons, List.all_nil, Bool.and_true, node31_s4_r0, node31_s4_r1, node31_s4_r2, node31_s4_r3, node31_s4_r4, node31_s4_r5, node31_s4_r6])
    (by decide +kernel)

theorem node31_s5_r0 : rowOK node31 (2, 0) (0, 3) node31g5 = true := by decide +kernel

theorem node31_s5_r1 : rowOK node31 (2, 0) (0, 2) node31g5 = true := by decide +kernel

theorem node31_s5_r2 : rowOK node31 (2, 0) (0, 1) node31g5 = true := by decide +kernel

theorem node31_s5_r3 : rowOK node31 (2, 0) (0, 0) node31g5 = true := by decide +kernel

theorem node31_s5_r4 : rowOK node31 (2, 0) (1, 0) node31g5 = true := by decide +kernel

theorem node31_s5_r5 : rowOK node31 (2, 0) (2, 0) node31g5 = true := by decide +kernel

theorem node31_s5_r6 : rowOK node31 (2, 0) (3, 0) node31g5 = true := by decide +kernel

theorem node31_s5 : sliceOK node31 (2, 0) node31g5 = true :=
  slice_of_rows node31 2 node31g5 3 3 5 6 7 rfl
    (by rw [show rowsOf 2 3 = [(0, 3), (0, 2), (0, 1), (0, 0), (1, 0), (2, 0), (3, 0)] from rfl]; simp only [List.all_cons, List.all_nil, Bool.and_true, node31_s5_r0, node31_s5_r1, node31_s5_r2, node31_s5_r3, node31_s5_r4, node31_s5_r5, node31_s5_r6])
    (by decide +kernel)

theorem node31_s6_r0 : rowOK node31 (3, 0) (0, 3) node31g6 = true := by decide +kernel

theorem node31_s6_r1 : rowOK node31 (3, 0) (0, 2) node31g6 = true := by decide +kernel

theorem node31_s6_r2 : rowOK node31 (3, 0) (0, 1) node31g6 = true := by decide +kernel

theorem node31_s6_r3 : rowOK node31 (3, 0) (0, 0) node31g6 = true := by decide +kernel

theorem node31_s6_r4 : rowOK node31 (3, 0) (1, 0) node31g6 = true := by decide +kernel

theorem node31_s6_r5 : rowOK node31 (3, 0) (2, 0) node31g6 = true := by decide +kernel

theorem node31_s6_r6 : rowOK node31 (3, 0) (3, 0) node31g6 = true := by decide +kernel

theorem node31_s6 : sliceOK node31 (3, 0) node31g6 = true :=
  slice_of_rows node31 3 node31g6 3 3 5 6 7 rfl
    (by rw [show rowsOf 3 3 = [(0, 3), (0, 2), (0, 1), (0, 0), (1, 0), (2, 0), (3, 0)] from rfl]; simp only [List.all_cons, List.all_nil, Bool.and_true, node31_s6_r0, node31_s6_r1, node31_s6_r2, node31_s6_r3, node31_s6_r4, node31_s6_r5, node31_s6_r6])
    (by decide +kernel)

end Gen6.Top
