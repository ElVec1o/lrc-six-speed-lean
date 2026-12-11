import LRSpectrumFull.Sext6.Gen6.TopData.N27d
import LRSpectrumFull.Sext6.Gen6.TopAsm6

namespace Gen6.Top

set_option Elab.async false

theorem node27_s0 : sliceOK node27 (0, 3) ([] : List TChild) = true := by decide +kernel

theorem node27_s1 : sliceOK node27 (0, 2) ([] : List TChild) = true := by decide +kernel

theorem node27_s2 : sliceOK node27 (0, 1) ([] : List TChild) = true := by decide +kernel

theorem node27_s3_r3 : rowOK node27 (0, 0) (0, 0) node27g3 = true := by decide +kernel

theorem node27_s3_r4 : rowOK node27 (0, 0) (1, 0) node27g3 = true := by decide +kernel

theorem node27_s3_r5 : rowOK node27 (0, 0) (2, 0) node27g3 = true := by decide +kernel

theorem node27_s3_r6 : rowOK node27 (0, 0) (3, 0) node27g3 = true := by decide +kernel

theorem node27_s3 : sliceOK node27 (0, 0) node27g3 = true :=
  slice_of_rows node27 0 node27g3 3 3 5 6 6 rfl
    (by rw [show rowsOf 0 3 = [(0, 0), (1, 0), (2, 0), (3, 0)] from rfl]; simp only [List.all_cons, List.all_nil, Bool.and_true, node27_s3_r3, node27_s3_r4, node27_s3_r5, node27_s3_r6])
    (by decide +kernel)

theorem node27_s4_r0 : rowOK node27 (1, 0) (0, 3) node27g4 = true := by decide +kernel

theorem node27_s4_r1 : rowOK node27 (1, 0) (0, 2) node27g4 = true := by decide +kernel

theorem node27_s4_r2 : rowOK node27 (1, 0) (0, 1) node27g4 = true := by decide +kernel

theorem node27_s4_r3 : rowOK node27 (1, 0) (0, 0) node27g4 = true := by decide +kernel

theorem node27_s4_r4 : rowOK node27 (1, 0) (1, 0) node27g4 = true := by decide +kernel

theorem node27_s4_r5 : rowOK node27 (1, 0) (2, 0) node27g4 = true := by decide +kernel

theorem node27_s4_r6 : rowOK node27 (1, 0) (3, 0) node27g4 = true := by decide +kernel

theorem node27_s4 : sliceOK node27 (1, 0) node27g4 = true :=
  slice_of_rows node27 1 node27g4 3 3 5 6 6 rfl
    (by rw [show rowsOf 1 3 = [(0, 3), (0, 2), (0, 1), (0, 0), (1, 0), (2, 0), (3, 0)] from rfl]; simp only [List.all_cons, List.all_nil, Bool.and_true, node27_s4_r0, node27_s4_r1, node27_s4_r2, node27_s4_r3, node27_s4_r4, node27_s4_r5, node27_s4_r6])
    (by decide +kernel)

theorem node27_s5_r0 : rowOK node27 (2, 0) (0, 3) node27g5 = true := by decide +kernel

theorem node27_s5_r1 : rowOK node27 (2, 0) (0, 2) node27g5 = true := by decide +kernel

theorem node27_s5_r2 : rowOK node27 (2, 0) (0, 1) node27g5 = true := by decide +kernel

theorem node27_s5_r3 : rowOK node27 (2, 0) (0, 0) node27g5 = true := by decide +kernel

theorem node27_s5_r4 : rowOK node27 (2, 0) (1, 0) node27g5 = true := by decide +kernel

theorem node27_s5_r5 : rowOK node27 (2, 0) (2, 0) node27g5 = true := by decide +kernel

theorem node27_s5_r6 : rowOK node27 (2, 0) (3, 0) node27g5 = true := by decide +kernel

theorem node27_s5 : sliceOK node27 (2, 0) node27g5 = true :=
  slice_of_rows node27 2 node27g5 3 3 5 6 6 rfl
    (by rw [show rowsOf 2 3 = [(0, 3), (0, 2), (0, 1), (0, 0), (1, 0), (2, 0), (3, 0)] from rfl]; simp only [List.all_cons, List.all_nil, Bool.and_true, node27_s5_r0, node27_s5_r1, node27_s5_r2, node27_s5_r3, node27_s5_r4, node27_s5_r5, node27_s5_r6])
    (by decide +kernel)

theorem node27_s6_r0 : rowOK node27 (3, 0) (0, 3) node27g6 = true := by decide +kernel

theorem node27_s6_r1 : rowOK node27 (3, 0) (0, 2) node27g6 = true := by decide +kernel

theorem node27_s6_r2 : rowOK node27 (3, 0) (0, 1) node27g6 = true := by decide +kernel

theorem node27_s6_r3 : rowOK node27 (3, 0) (0, 0) node27g6 = true := by decide +kernel

theorem node27_s6_r4 : rowOK node27 (3, 0) (1, 0) node27g6 = true := by decide +kernel

theorem node27_s6_r5 : rowOK node27 (3, 0) (2, 0) node27g6 = true := by decide +kernel

theorem node27_s6_r6 : rowOK node27 (3, 0) (3, 0) node27g6 = true := by decide +kernel

theorem node27_s6 : sliceOK node27 (3, 0) node27g6 = true :=
  slice_of_rows node27 3 node27g6 3 3 5 6 6 rfl
    (by rw [show rowsOf 3 3 = [(0, 3), (0, 2), (0, 1), (0, 0), (1, 0), (2, 0), (3, 0)] from rfl]; simp only [List.all_cons, List.all_nil, Bool.and_true, node27_s6_r0, node27_s6_r1, node27_s6_r2, node27_s6_r3, node27_s6_r4, node27_s6_r5, node27_s6_r6])
    (by decide +kernel)

end Gen6.Top
