import LRSpectrumFull.Sext6.Gen6.TopData.N26d
import LRSpectrumFull.Sext6.Gen6.TopAsm6

namespace Gen6.Top

set_option Elab.async false

theorem node26_s0 : sliceOK node26 (0, 3) ([] : List TChild) = true := by decide +kernel

theorem node26_s1 : sliceOK node26 (0, 2) ([] : List TChild) = true := by decide +kernel

theorem node26_s2 : sliceOK node26 (0, 1) ([] : List TChild) = true := by decide +kernel

theorem node26_s3_r3 : rowOK node26 (0, 0) (0, 0) node26g3 = true := by decide +kernel

theorem node26_s3_r4 : rowOK node26 (0, 0) (1, 0) node26g3 = true := by decide +kernel

theorem node26_s3_r5 : rowOK node26 (0, 0) (2, 0) node26g3 = true := by decide +kernel

theorem node26_s3_r6 : rowOK node26 (0, 0) (3, 0) node26g3 = true := by decide +kernel

theorem node26_s3 : sliceOK node26 (0, 0) node26g3 = true :=
  slice_of_rows node26 0 node26g3 3 3 3 6 8 rfl
    (by rw [show rowsOf 0 3 = [(0, 0), (1, 0), (2, 0), (3, 0)] from rfl]; simp only [List.all_cons, List.all_nil, Bool.and_true, node26_s3_r3, node26_s3_r4, node26_s3_r5, node26_s3_r6])
    (by decide +kernel)

theorem node26_s4_r0 : rowOK node26 (1, 0) (0, 3) node26g4 = true := by decide +kernel

theorem node26_s4_r1 : rowOK node26 (1, 0) (0, 2) node26g4 = true := by decide +kernel

theorem node26_s4_r2 : rowOK node26 (1, 0) (0, 1) node26g4 = true := by decide +kernel

theorem node26_s4_r3 : rowOK node26 (1, 0) (0, 0) node26g4 = true := by decide +kernel

theorem node26_s4_r4 : rowOK node26 (1, 0) (1, 0) node26g4 = true := by decide +kernel

theorem node26_s4_r5 : rowOK node26 (1, 0) (2, 0) node26g4 = true := by decide +kernel

theorem node26_s4_r6 : rowOK node26 (1, 0) (3, 0) node26g4 = true := by decide +kernel

theorem node26_s4 : sliceOK node26 (1, 0) node26g4 = true :=
  slice_of_rows node26 1 node26g4 3 3 3 6 8 rfl
    (by rw [show rowsOf 1 3 = [(0, 3), (0, 2), (0, 1), (0, 0), (1, 0), (2, 0), (3, 0)] from rfl]; simp only [List.all_cons, List.all_nil, Bool.and_true, node26_s4_r0, node26_s4_r1, node26_s4_r2, node26_s4_r3, node26_s4_r4, node26_s4_r5, node26_s4_r6])
    (by decide +kernel)

theorem node26_s5_r0 : rowOK node26 (2, 0) (0, 3) node26g5 = true := by decide +kernel

theorem node26_s5_r1 : rowOK node26 (2, 0) (0, 2) node26g5 = true := by decide +kernel

theorem node26_s5_r2 : rowOK node26 (2, 0) (0, 1) node26g5 = true := by decide +kernel

theorem node26_s5_r3 : rowOK node26 (2, 0) (0, 0) node26g5 = true := by decide +kernel

theorem node26_s5_r4 : rowOK node26 (2, 0) (1, 0) node26g5 = true := by decide +kernel

theorem node26_s5_r5 : rowOK node26 (2, 0) (2, 0) node26g5 = true := by decide +kernel

theorem node26_s5_r6 : rowOK node26 (2, 0) (3, 0) node26g5 = true := by decide +kernel

theorem node26_s5 : sliceOK node26 (2, 0) node26g5 = true :=
  slice_of_rows node26 2 node26g5 3 3 3 6 8 rfl
    (by rw [show rowsOf 2 3 = [(0, 3), (0, 2), (0, 1), (0, 0), (1, 0), (2, 0), (3, 0)] from rfl]; simp only [List.all_cons, List.all_nil, Bool.and_true, node26_s5_r0, node26_s5_r1, node26_s5_r2, node26_s5_r3, node26_s5_r4, node26_s5_r5, node26_s5_r6])
    (by decide +kernel)

theorem node26_s6_r0 : rowOK node26 (3, 0) (0, 3) node26g6 = true := by decide +kernel

theorem node26_s6_r1 : rowOK node26 (3, 0) (0, 2) node26g6 = true := by decide +kernel

theorem node26_s6_r2 : rowOK node26 (3, 0) (0, 1) node26g6 = true := by decide +kernel

theorem node26_s6_r3 : rowOK node26 (3, 0) (0, 0) node26g6 = true := by decide +kernel

theorem node26_s6_r4 : rowOK node26 (3, 0) (1, 0) node26g6 = true := by decide +kernel

theorem node26_s6_r5 : rowOK node26 (3, 0) (2, 0) node26g6 = true := by decide +kernel

theorem node26_s6_r6 : rowOK node26 (3, 0) (3, 0) node26g6 = true := by decide +kernel

theorem node26_s6 : sliceOK node26 (3, 0) node26g6 = true :=
  slice_of_rows node26 3 node26g6 3 3 3 6 8 rfl
    (by rw [show rowsOf 3 3 = [(0, 3), (0, 2), (0, 1), (0, 0), (1, 0), (2, 0), (3, 0)] from rfl]; simp only [List.all_cons, List.all_nil, Bool.and_true, node26_s6_r0, node26_s6_r1, node26_s6_r2, node26_s6_r3, node26_s6_r4, node26_s6_r5, node26_s6_r6])
    (by decide +kernel)

end Gen6.Top
