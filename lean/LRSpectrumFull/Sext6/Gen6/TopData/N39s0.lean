import LRSpectrumFull.Sext6.Gen6.TopData.N39d
import LRSpectrumFull.Sext6.Gen6.TopAsm6

namespace Gen6.Top

set_option Elab.async false

theorem node39_s0 : sliceOK node39 (0, 3) ([] : List TChild) = true := by decide +kernel

theorem node39_s1 : sliceOK node39 (0, 2) ([] : List TChild) = true := by decide +kernel

theorem node39_s2 : sliceOK node39 (0, 1) ([] : List TChild) = true := by decide +kernel

theorem node39_s3_r3 : rowOK node39 (0, 0) (0, 0) node39g3 = true := by decide +kernel

theorem node39_s3_r4 : rowOK node39 (0, 0) (1, 0) node39g3 = true := by decide +kernel

theorem node39_s3_r5 : rowOK node39 (0, 0) (2, 0) node39g3 = true := by decide +kernel

theorem node39_s3_r6 : rowOK node39 (0, 0) (3, 0) node39g3 = true := by decide +kernel

theorem node39_s3 : sliceOK node39 (0, 0) node39g3 = true :=
  slice_of_rows node39 0 node39g3 3 3 3 5 11 rfl
    (by rw [show rowsOf 0 3 = [(0, 0), (1, 0), (2, 0), (3, 0)] from rfl]; simp only [List.all_cons, List.all_nil, Bool.and_true, node39_s3_r3, node39_s3_r4, node39_s3_r5, node39_s3_r6])
    (by decide +kernel)

theorem node39_s4_r0 : rowOK node39 (1, 0) (0, 3) node39g4 = true := by decide +kernel

theorem node39_s4_r1 : rowOK node39 (1, 0) (0, 2) node39g4 = true := by decide +kernel

theorem node39_s4_r2 : rowOK node39 (1, 0) (0, 1) node39g4 = true := by decide +kernel

theorem node39_s4_r3 : rowOK node39 (1, 0) (0, 0) node39g4 = true := by decide +kernel

theorem node39_s4_r4 : rowOK node39 (1, 0) (1, 0) node39g4 = true := by decide +kernel

theorem node39_s4_r5 : rowOK node39 (1, 0) (2, 0) node39g4 = true := by decide +kernel

theorem node39_s4_r6 : rowOK node39 (1, 0) (3, 0) node39g4 = true := by decide +kernel

theorem node39_s4 : sliceOK node39 (1, 0) node39g4 = true :=
  slice_of_rows node39 1 node39g4 3 3 3 5 11 rfl
    (by rw [show rowsOf 1 3 = [(0, 3), (0, 2), (0, 1), (0, 0), (1, 0), (2, 0), (3, 0)] from rfl]; simp only [List.all_cons, List.all_nil, Bool.and_true, node39_s4_r0, node39_s4_r1, node39_s4_r2, node39_s4_r3, node39_s4_r4, node39_s4_r5, node39_s4_r6])
    (by decide +kernel)

theorem node39_s5_r0 : rowOK node39 (2, 0) (0, 3) node39g5 = true := by decide +kernel

theorem node39_s5_r1 : rowOK node39 (2, 0) (0, 2) node39g5 = true := by decide +kernel

theorem node39_s5_r2 : rowOK node39 (2, 0) (0, 1) node39g5 = true := by decide +kernel

theorem node39_s5_r3 : rowOK node39 (2, 0) (0, 0) node39g5 = true := by decide +kernel

theorem node39_s5_r4 : rowOK node39 (2, 0) (1, 0) node39g5 = true := by decide +kernel

theorem node39_s5_r5 : rowOK node39 (2, 0) (2, 0) node39g5 = true := by decide +kernel

theorem node39_s5_r6 : rowOK node39 (2, 0) (3, 0) node39g5 = true := by decide +kernel

theorem node39_s5 : sliceOK node39 (2, 0) node39g5 = true :=
  slice_of_rows node39 2 node39g5 3 3 3 5 11 rfl
    (by rw [show rowsOf 2 3 = [(0, 3), (0, 2), (0, 1), (0, 0), (1, 0), (2, 0), (3, 0)] from rfl]; simp only [List.all_cons, List.all_nil, Bool.and_true, node39_s5_r0, node39_s5_r1, node39_s5_r2, node39_s5_r3, node39_s5_r4, node39_s5_r5, node39_s5_r6])
    (by decide +kernel)

theorem node39_s6_r0 : rowOK node39 (3, 0) (0, 3) node39g6 = true := by decide +kernel

theorem node39_s6_r1 : rowOK node39 (3, 0) (0, 2) node39g6 = true := by decide +kernel

theorem node39_s6_r2 : rowOK node39 (3, 0) (0, 1) node39g6 = true := by decide +kernel

theorem node39_s6_r3 : rowOK node39 (3, 0) (0, 0) node39g6 = true := by decide +kernel

theorem node39_s6_r4 : rowOK node39 (3, 0) (1, 0) node39g6 = true := by decide +kernel

theorem node39_s6_r5 : rowOK node39 (3, 0) (2, 0) node39g6 = true := by decide +kernel

theorem node39_s6_r6 : rowOK node39 (3, 0) (3, 0) node39g6 = true := by decide +kernel

theorem node39_s6 : sliceOK node39 (3, 0) node39g6 = true :=
  slice_of_rows node39 3 node39g6 3 3 3 5 11 rfl
    (by rw [show rowsOf 3 3 = [(0, 3), (0, 2), (0, 1), (0, 0), (1, 0), (2, 0), (3, 0)] from rfl]; simp only [List.all_cons, List.all_nil, Bool.and_true, node39_s6_r0, node39_s6_r1, node39_s6_r2, node39_s6_r3, node39_s6_r4, node39_s6_r5, node39_s6_r6])
    (by decide +kernel)

end Gen6.Top
