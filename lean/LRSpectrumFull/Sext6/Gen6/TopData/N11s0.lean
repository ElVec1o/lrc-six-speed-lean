import LRSpectrumFull.Sext6.Gen6.TopData.N11d
import LRSpectrumFull.Sext6.Gen6.TopAsm6

namespace Gen6.Top

set_option Elab.async false

theorem node11_s0 : sliceOK node11 (0, 3) ([] : List TChild) = true := by decide +kernel

theorem node11_s1 : sliceOK node11 (0, 2) ([] : List TChild) = true := by decide +kernel

theorem node11_s2 : sliceOK node11 (0, 1) ([] : List TChild) = true := by decide +kernel

theorem node11_s3_r3 : rowOK node11 (0, 0) (0, 0) node11g3 = true := by decide +kernel

theorem node11_s3_r4 : rowOK node11 (0, 0) (1, 0) node11g3 = true := by decide +kernel

theorem node11_s3_r5 : rowOK node11 (0, 0) (2, 0) node11g3 = true := by decide +kernel

theorem node11_s3_r6 : rowOK node11 (0, 0) (3, 0) node11g3 = true := by decide +kernel

theorem node11_s3 : sliceOK node11 (0, 0) node11g3 = true :=
  slice_of_rows node11 0 node11g3 3 3 5 5 6 rfl
    (by rw [show rowsOf 0 3 = [(0, 0), (1, 0), (2, 0), (3, 0)] from rfl]; simp only [List.all_cons, List.all_nil, Bool.and_true, node11_s3_r3, node11_s3_r4, node11_s3_r5, node11_s3_r6])
    (by decide +kernel)

theorem node11_s4_r0 : rowOK node11 (1, 0) (0, 3) node11g4 = true := by decide +kernel

theorem node11_s4_r1 : rowOK node11 (1, 0) (0, 2) node11g4 = true := by decide +kernel

theorem node11_s4_r2 : rowOK node11 (1, 0) (0, 1) node11g4 = true := by decide +kernel

theorem node11_s4_r3 : rowOK node11 (1, 0) (0, 0) node11g4 = true := by decide +kernel

theorem node11_s4_r4 : rowOK node11 (1, 0) (1, 0) node11g4 = true := by decide +kernel

theorem node11_s4_r5 : rowOK node11 (1, 0) (2, 0) node11g4 = true := by decide +kernel

theorem node11_s4_r6 : rowOK node11 (1, 0) (3, 0) node11g4 = true := by decide +kernel

theorem node11_s4 : sliceOK node11 (1, 0) node11g4 = true :=
  slice_of_rows node11 1 node11g4 3 3 5 5 6 rfl
    (by rw [show rowsOf 1 3 = [(0, 3), (0, 2), (0, 1), (0, 0), (1, 0), (2, 0), (3, 0)] from rfl]; simp only [List.all_cons, List.all_nil, Bool.and_true, node11_s4_r0, node11_s4_r1, node11_s4_r2, node11_s4_r3, node11_s4_r4, node11_s4_r5, node11_s4_r6])
    (by decide +kernel)

theorem node11_s5_r0 : rowOK node11 (2, 0) (0, 3) node11g5 = true := by decide +kernel

theorem node11_s5_r1 : rowOK node11 (2, 0) (0, 2) node11g5 = true := by decide +kernel

theorem node11_s5_r2 : rowOK node11 (2, 0) (0, 1) node11g5 = true := by decide +kernel

theorem node11_s5_r3 : rowOK node11 (2, 0) (0, 0) node11g5 = true := by decide +kernel

theorem node11_s5_r4 : rowOK node11 (2, 0) (1, 0) node11g5 = true := by decide +kernel

theorem node11_s5_r5 : rowOK node11 (2, 0) (2, 0) node11g5 = true := by decide +kernel

theorem node11_s5_r6 : rowOK node11 (2, 0) (3, 0) node11g5 = true := by decide +kernel

theorem node11_s5 : sliceOK node11 (2, 0) node11g5 = true :=
  slice_of_rows node11 2 node11g5 3 3 5 5 6 rfl
    (by rw [show rowsOf 2 3 = [(0, 3), (0, 2), (0, 1), (0, 0), (1, 0), (2, 0), (3, 0)] from rfl]; simp only [List.all_cons, List.all_nil, Bool.and_true, node11_s5_r0, node11_s5_r1, node11_s5_r2, node11_s5_r3, node11_s5_r4, node11_s5_r5, node11_s5_r6])
    (by decide +kernel)

theorem node11_s6_r0 : rowOK node11 (3, 0) (0, 3) node11g6 = true := by decide +kernel

theorem node11_s6_r1 : rowOK node11 (3, 0) (0, 2) node11g6 = true := by decide +kernel

theorem node11_s6_r2 : rowOK node11 (3, 0) (0, 1) node11g6 = true := by decide +kernel

theorem node11_s6_r3 : rowOK node11 (3, 0) (0, 0) node11g6 = true := by decide +kernel

theorem node11_s6_r4 : rowOK node11 (3, 0) (1, 0) node11g6 = true := by decide +kernel

theorem node11_s6_r5 : rowOK node11 (3, 0) (2, 0) node11g6 = true := by decide +kernel

theorem node11_s6_r6 : rowOK node11 (3, 0) (3, 0) node11g6 = true := by decide +kernel

theorem node11_s6 : sliceOK node11 (3, 0) node11g6 = true :=
  slice_of_rows node11 3 node11g6 3 3 5 5 6 rfl
    (by rw [show rowsOf 3 3 = [(0, 3), (0, 2), (0, 1), (0, 0), (1, 0), (2, 0), (3, 0)] from rfl]; simp only [List.all_cons, List.all_nil, Bool.and_true, node11_s6_r0, node11_s6_r1, node11_s6_r2, node11_s6_r3, node11_s6_r4, node11_s6_r5, node11_s6_r6])
    (by decide +kernel)

end Gen6.Top
