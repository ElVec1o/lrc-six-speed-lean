import LRSpectrumFull.Sext6.Gen6.TopData.N25d
import LRSpectrumFull.Sext6.Gen6.TopAsm6

namespace Gen6.Top

set_option Elab.async false

theorem node25_s0 : sliceOK node25 (0, 3) ([] : List TChild) = true := by decide +kernel

theorem node25_s1 : sliceOK node25 (0, 2) ([] : List TChild) = true := by decide +kernel

theorem node25_s2 : sliceOK node25 (0, 1) ([] : List TChild) = true := by decide +kernel

theorem node25_s3_r3 : rowOK node25 (0, 0) (0, 0) node25g3 = true := by decide +kernel

theorem node25_s3_r4 : rowOK node25 (0, 0) (1, 0) node25g3 = true := by decide +kernel

theorem node25_s3_r5 : rowOK node25 (0, 0) (2, 0) node25g3 = true := by decide +kernel

theorem node25_s3_r6 : rowOK node25 (0, 0) (3, 0) node25g3 = true := by decide +kernel

theorem node25_s3 : sliceOK node25 (0, 0) node25g3 = true :=
  slice_of_rows node25 0 node25g3 3 3 3 3 13 rfl
    (by rw [show rowsOf 0 3 = [(0, 0), (1, 0), (2, 0), (3, 0)] from rfl]; simp only [List.all_cons, List.all_nil, Bool.and_true, node25_s3_r3, node25_s3_r4, node25_s3_r5, node25_s3_r6])
    (by decide +kernel)

theorem node25_s4_r0 : rowOK node25 (1, 0) (0, 3) node25g4 = true := by decide +kernel

theorem node25_s4_r1 : rowOK node25 (1, 0) (0, 2) node25g4 = true := by decide +kernel

theorem node25_s4_r2 : rowOK node25 (1, 0) (0, 1) node25g4 = true := by decide +kernel

theorem node25_s4_r3 : rowOK node25 (1, 0) (0, 0) node25g4 = true := by decide +kernel

theorem node25_s4_r4 : rowOK node25 (1, 0) (1, 0) node25g4 = true := by decide +kernel

theorem node25_s4_r5 : rowOK node25 (1, 0) (2, 0) node25g4 = true := by decide +kernel

theorem node25_s4_r6 : rowOK node25 (1, 0) (3, 0) node25g4 = true := by decide +kernel

theorem node25_s4 : sliceOK node25 (1, 0) node25g4 = true :=
  slice_of_rows node25 1 node25g4 3 3 3 3 13 rfl
    (by rw [show rowsOf 1 3 = [(0, 3), (0, 2), (0, 1), (0, 0), (1, 0), (2, 0), (3, 0)] from rfl]; simp only [List.all_cons, List.all_nil, Bool.and_true, node25_s4_r0, node25_s4_r1, node25_s4_r2, node25_s4_r3, node25_s4_r4, node25_s4_r5, node25_s4_r6])
    (by decide +kernel)

theorem node25_s5_r0 : rowOK node25 (2, 0) (0, 3) node25g5 = true := by decide +kernel

theorem node25_s5_r1 : rowOK node25 (2, 0) (0, 2) node25g5 = true := by decide +kernel

theorem node25_s5_r2 : rowOK node25 (2, 0) (0, 1) node25g5 = true := by decide +kernel

theorem node25_s5_r3 : rowOK node25 (2, 0) (0, 0) node25g5 = true := by decide +kernel

theorem node25_s5_r4 : rowOK node25 (2, 0) (1, 0) node25g5 = true := by decide +kernel

theorem node25_s5_r5 : rowOK node25 (2, 0) (2, 0) node25g5 = true := by decide +kernel

theorem node25_s5_r6 : rowOK node25 (2, 0) (3, 0) node25g5 = true := by decide +kernel

theorem node25_s5 : sliceOK node25 (2, 0) node25g5 = true :=
  slice_of_rows node25 2 node25g5 3 3 3 3 13 rfl
    (by rw [show rowsOf 2 3 = [(0, 3), (0, 2), (0, 1), (0, 0), (1, 0), (2, 0), (3, 0)] from rfl]; simp only [List.all_cons, List.all_nil, Bool.and_true, node25_s5_r0, node25_s5_r1, node25_s5_r2, node25_s5_r3, node25_s5_r4, node25_s5_r5, node25_s5_r6])
    (by decide +kernel)

theorem node25_s6_r0 : rowOK node25 (3, 0) (0, 3) node25g6 = true := by decide +kernel

theorem node25_s6_r1 : rowOK node25 (3, 0) (0, 2) node25g6 = true := by decide +kernel

theorem node25_s6_r2 : rowOK node25 (3, 0) (0, 1) node25g6 = true := by decide +kernel

theorem node25_s6_r3 : rowOK node25 (3, 0) (0, 0) node25g6 = true := by decide +kernel

theorem node25_s6_r4 : rowOK node25 (3, 0) (1, 0) node25g6 = true := by decide +kernel

theorem node25_s6_r5 : rowOK node25 (3, 0) (2, 0) node25g6 = true := by decide +kernel

theorem node25_s6_r6 : rowOK node25 (3, 0) (3, 0) node25g6 = true := by decide +kernel

theorem node25_s6 : sliceOK node25 (3, 0) node25g6 = true :=
  slice_of_rows node25 3 node25g6 3 3 3 3 13 rfl
    (by rw [show rowsOf 3 3 = [(0, 3), (0, 2), (0, 1), (0, 0), (1, 0), (2, 0), (3, 0)] from rfl]; simp only [List.all_cons, List.all_nil, Bool.and_true, node25_s6_r0, node25_s6_r1, node25_s6_r2, node25_s6_r3, node25_s6_r4, node25_s6_r5, node25_s6_r6])
    (by decide +kernel)

end Gen6.Top
