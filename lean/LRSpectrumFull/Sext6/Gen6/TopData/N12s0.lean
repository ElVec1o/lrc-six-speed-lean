import LRSpectrumFull.Sext6.Gen6.TopData.N12d
import LRSpectrumFull.Sext6.Gen6.TopAsm6

namespace Gen6.Top

set_option Elab.async false

theorem node12_s0 : sliceOK node12 (0, 4) ([] : List TChild) = true := by decide +kernel

theorem node12_s1 : sliceOK node12 (0, 3) ([] : List TChild) = true := by decide +kernel

theorem node12_s2 : sliceOK node12 (0, 2) ([] : List TChild) = true := by decide +kernel

theorem node12_s3 : sliceOK node12 (0, 1) ([] : List TChild) = true := by decide +kernel

theorem node12_s4_r5 : rowOK node12 (0, 0) (0, 0) node12g4 = true := by decide +kernel

theorem node12_s4_r6 : rowOK node12 (0, 0) (1, 0) node12g4 = true := by decide +kernel

theorem node12_s4_r7 : rowOK node12 (0, 0) (2, 0) node12g4 = true := by decide +kernel

theorem node12_s4_r8 : rowOK node12 (0, 0) (3, 0) node12g4 = true := by decide +kernel

theorem node12_s4_r9 : rowOK node12 (0, 0) (4, 0) node12g4 = true := by decide +kernel

theorem node12_s4_r10 : rowOK node12 (0, 0) (5, 0) node12g4 = true := by decide +kernel

theorem node12_s4 : sliceOK node12 (0, 0) node12g4 = true :=
  slice_of_rows node12 0 node12g4 4 5 5 5 7 rfl
    (by rw [show rowsOf 0 5 = [(0, 0), (1, 0), (2, 0), (3, 0), (4, 0), (5, 0)] from rfl]; simp only [List.all_cons, List.all_nil, Bool.and_true, node12_s4_r5, node12_s4_r6, node12_s4_r7, node12_s4_r8, node12_s4_r9, node12_s4_r10])
    (by decide +kernel)

theorem node12_s5_r0 : rowOK node12 (1, 0) (0, 5) node12g5 = true := by decide +kernel

theorem node12_s5_r1 : rowOK node12 (1, 0) (0, 4) node12g5 = true := by decide +kernel

theorem node12_s5_r2 : rowOK node12 (1, 0) (0, 3) node12g5 = true := by decide +kernel

theorem node12_s5_r3 : rowOK node12 (1, 0) (0, 2) node12g5 = true := by decide +kernel

theorem node12_s5_r4 : rowOK node12 (1, 0) (0, 1) node12g5 = true := by decide +kernel

theorem node12_s5_r5 : rowOK node12 (1, 0) (0, 0) node12g5 = true := by decide +kernel

theorem node12_s5_r6 : rowOK node12 (1, 0) (1, 0) node12g5 = true := by decide +kernel

theorem node12_s5_r7 : rowOK node12 (1, 0) (2, 0) node12g5 = true := by decide +kernel

theorem node12_s5_r8 : rowOK node12 (1, 0) (3, 0) node12g5 = true := by decide +kernel

theorem node12_s5_r9 : rowOK node12 (1, 0) (4, 0) node12g5 = true := by decide +kernel

theorem node12_s5_r10 : rowOK node12 (1, 0) (5, 0) node12g5 = true := by decide +kernel

theorem node12_s5 : sliceOK node12 (1, 0) node12g5 = true :=
  slice_of_rows node12 1 node12g5 4 5 5 5 7 rfl
    (by rw [show rowsOf 1 5 = [(0, 5), (0, 4), (0, 3), (0, 2), (0, 1), (0, 0), (1, 0), (2, 0), (3, 0), (4, 0), (5, 0)] from rfl]; simp only [List.all_cons, List.all_nil, Bool.and_true, node12_s5_r0, node12_s5_r1, node12_s5_r2, node12_s5_r3, node12_s5_r4, node12_s5_r5, node12_s5_r6, node12_s5_r7, node12_s5_r8, node12_s5_r9, node12_s5_r10])
    (by decide +kernel)

theorem node12_s6_r0 : rowOK node12 (2, 0) (0, 5) node12g6 = true := by decide +kernel

theorem node12_s6_r1 : rowOK node12 (2, 0) (0, 4) node12g6 = true := by decide +kernel

theorem node12_s6_r2 : rowOK node12 (2, 0) (0, 3) node12g6 = true := by decide +kernel

theorem node12_s6_r3 : rowOK node12 (2, 0) (0, 2) node12g6 = true := by decide +kernel

theorem node12_s6_r4 : rowOK node12 (2, 0) (0, 1) node12g6 = true := by decide +kernel

theorem node12_s6_r5 : rowOK node12 (2, 0) (0, 0) node12g6 = true := by decide +kernel

theorem node12_s6_r6 : rowOK node12 (2, 0) (1, 0) node12g6 = true := by decide +kernel

theorem node12_s6_r7 : rowOK node12 (2, 0) (2, 0) node12g6 = true := by decide +kernel

theorem node12_s6_r8 : rowOK node12 (2, 0) (3, 0) node12g6 = true := by decide +kernel

theorem node12_s6_r9 : rowOK node12 (2, 0) (4, 0) node12g6 = true := by decide +kernel

theorem node12_s6_r10 : rowOK node12 (2, 0) (5, 0) node12g6 = true := by decide +kernel

theorem node12_s6 : sliceOK node12 (2, 0) node12g6 = true :=
  slice_of_rows node12 2 node12g6 4 5 5 5 7 rfl
    (by rw [show rowsOf 2 5 = [(0, 5), (0, 4), (0, 3), (0, 2), (0, 1), (0, 0), (1, 0), (2, 0), (3, 0), (4, 0), (5, 0)] from rfl]; simp only [List.all_cons, List.all_nil, Bool.and_true, node12_s6_r0, node12_s6_r1, node12_s6_r2, node12_s6_r3, node12_s6_r4, node12_s6_r5, node12_s6_r6, node12_s6_r7, node12_s6_r8, node12_s6_r9, node12_s6_r10])
    (by decide +kernel)

theorem node12_s7_r0 : rowOK node12 (3, 0) (0, 5) node12g7 = true := by decide +kernel

theorem node12_s7_r1 : rowOK node12 (3, 0) (0, 4) node12g7 = true := by decide +kernel

theorem node12_s7_r2 : rowOK node12 (3, 0) (0, 3) node12g7 = true := by decide +kernel

theorem node12_s7_r3 : rowOK node12 (3, 0) (0, 2) node12g7 = true := by decide +kernel

theorem node12_s7_r4 : rowOK node12 (3, 0) (0, 1) node12g7 = true := by decide +kernel

theorem node12_s7_r5 : rowOK node12 (3, 0) (0, 0) node12g7 = true := by decide +kernel

theorem node12_s7_r6 : rowOK node12 (3, 0) (1, 0) node12g7 = true := by decide +kernel

theorem node12_s7_r7 : rowOK node12 (3, 0) (2, 0) node12g7 = true := by decide +kernel

theorem node12_s7_r8 : rowOK node12 (3, 0) (3, 0) node12g7 = true := by decide +kernel

theorem node12_s7_r9 : rowOK node12 (3, 0) (4, 0) node12g7 = true := by decide +kernel

theorem node12_s7_r10 : rowOK node12 (3, 0) (5, 0) node12g7 = true := by decide +kernel

theorem node12_s7 : sliceOK node12 (3, 0) node12g7 = true :=
  slice_of_rows node12 3 node12g7 4 5 5 5 7 rfl
    (by rw [show rowsOf 3 5 = [(0, 5), (0, 4), (0, 3), (0, 2), (0, 1), (0, 0), (1, 0), (2, 0), (3, 0), (4, 0), (5, 0)] from rfl]; simp only [List.all_cons, List.all_nil, Bool.and_true, node12_s7_r0, node12_s7_r1, node12_s7_r2, node12_s7_r3, node12_s7_r4, node12_s7_r5, node12_s7_r6, node12_s7_r7, node12_s7_r8, node12_s7_r9, node12_s7_r10])
    (by decide +kernel)

theorem node12_s8_r0 : rowOK node12 (4, 0) (0, 5) node12g8 = true := by decide +kernel

theorem node12_s8_r1 : rowOK node12 (4, 0) (0, 4) node12g8 = true := by decide +kernel

theorem node12_s8_r2 : rowOK node12 (4, 0) (0, 3) node12g8 = true := by decide +kernel

theorem node12_s8_r3 : rowOK node12 (4, 0) (0, 2) node12g8 = true := by decide +kernel

theorem node12_s8_r4 : rowOK node12 (4, 0) (0, 1) node12g8 = true := by decide +kernel

theorem node12_s8_r5 : rowOK node12 (4, 0) (0, 0) node12g8 = true := by decide +kernel

theorem node12_s8_r6 : rowOK node12 (4, 0) (1, 0) node12g8 = true := by decide +kernel

theorem node12_s8_r7 : rowOK node12 (4, 0) (2, 0) node12g8 = true := by decide +kernel

theorem node12_s8_r8 : rowOK node12 (4, 0) (3, 0) node12g8 = true := by decide +kernel

theorem node12_s8_r9 : rowOK node12 (4, 0) (4, 0) node12g8 = true := by decide +kernel

theorem node12_s8_r10 : rowOK node12 (4, 0) (5, 0) node12g8 = true := by decide +kernel

theorem node12_s8 : sliceOK node12 (4, 0) node12g8 = true :=
  slice_of_rows node12 4 node12g8 4 5 5 5 7 rfl
    (by rw [show rowsOf 4 5 = [(0, 5), (0, 4), (0, 3), (0, 2), (0, 1), (0, 0), (1, 0), (2, 0), (3, 0), (4, 0), (5, 0)] from rfl]; simp only [List.all_cons, List.all_nil, Bool.and_true, node12_s8_r0, node12_s8_r1, node12_s8_r2, node12_s8_r3, node12_s8_r4, node12_s8_r5, node12_s8_r6, node12_s8_r7, node12_s8_r8, node12_s8_r9, node12_s8_r10])
    (by decide +kernel)

end Gen6.Top
