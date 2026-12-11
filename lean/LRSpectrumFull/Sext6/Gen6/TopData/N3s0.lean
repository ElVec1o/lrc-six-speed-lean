import LRSpectrumFull.Sext6.Gen6.TopData.N3d
import LRSpectrumFull.Sext6.Gen6.TopAsm6

namespace Gen6.Top

set_option Elab.async false

theorem node3_s0 : sliceOK node3 (0, 6) ([] : List TChild) = true := by decide +kernel

theorem node3_s1 : sliceOK node3 (0, 5) ([] : List TChild) = true := by decide +kernel

theorem node3_s2 : sliceOK node3 (0, 4) ([] : List TChild) = true := by decide +kernel

theorem node3_s3 : sliceOK node3 (0, 3) ([] : List TChild) = true := by decide +kernel

theorem node3_s4 : sliceOK node3 (0, 2) ([] : List TChild) = true := by decide +kernel

theorem node3_s5 : sliceOK node3 (0, 1) ([] : List TChild) = true := by decide +kernel

theorem node3_s6_r6 : rowOK node3 (0, 0) (0, 0) node3g6 = true := by decide +kernel

theorem node3_s6_r7 : rowOK node3 (0, 0) (1, 0) node3g6 = true := by decide +kernel

theorem node3_s6_r8 : rowOK node3 (0, 0) (2, 0) node3g6 = true := by decide +kernel

theorem node3_s6_r9 : rowOK node3 (0, 0) (3, 0) node3g6 = true := by decide +kernel

theorem node3_s6_r10 : rowOK node3 (0, 0) (4, 0) node3g6 = true := by decide +kernel

theorem node3_s6_r11 : rowOK node3 (0, 0) (5, 0) node3g6 = true := by decide +kernel

theorem node3_s6_r12 : rowOK node3 (0, 0) (6, 0) node3g6 = true := by decide +kernel

theorem node3_s6 : sliceOK node3 (0, 0) node3g6 = true :=
  slice_of_rows node3 0 node3g6 6 6 6 6 4 rfl
    (by rw [show rowsOf 0 6 = [(0, 0), (1, 0), (2, 0), (3, 0), (4, 0), (5, 0), (6, 0)] from rfl]; simp only [List.all_cons, List.all_nil, Bool.and_true, node3_s6_r6, node3_s6_r7, node3_s6_r8, node3_s6_r9, node3_s6_r10, node3_s6_r11, node3_s6_r12])
    (by decide +kernel)

theorem node3_s7_r0 : rowOK node3 (1, 0) (0, 6) node3g7 = true := by decide +kernel

theorem node3_s7_r1 : rowOK node3 (1, 0) (0, 5) node3g7 = true := by decide +kernel

theorem node3_s7_r2 : rowOK node3 (1, 0) (0, 4) node3g7 = true := by decide +kernel

theorem node3_s7_r3 : rowOK node3 (1, 0) (0, 3) node3g7 = true := by decide +kernel

theorem node3_s7_r4 : rowOK node3 (1, 0) (0, 2) node3g7 = true := by decide +kernel

theorem node3_s7_r5 : rowOK node3 (1, 0) (0, 1) node3g7 = true := by decide +kernel

theorem node3_s7_r6 : rowOK node3 (1, 0) (0, 0) node3g7 = true := by decide +kernel

theorem node3_s7_r7 : rowOK node3 (1, 0) (1, 0) node3g7 = true := by decide +kernel

theorem node3_s7_r8 : rowOK node3 (1, 0) (2, 0) node3g7 = true := by decide +kernel

theorem node3_s7_r9 : rowOK node3 (1, 0) (3, 0) node3g7 = true := by decide +kernel

theorem node3_s7_r10 : rowOK node3 (1, 0) (4, 0) node3g7 = true := by decide +kernel

theorem node3_s7_r11 : rowOK node3 (1, 0) (5, 0) node3g7 = true := by decide +kernel

theorem node3_s7_r12 : rowOK node3 (1, 0) (6, 0) node3g7 = true := by decide +kernel

theorem node3_s7 : sliceOK node3 (1, 0) node3g7 = true :=
  slice_of_rows node3 1 node3g7 6 6 6 6 4 rfl
    (by rw [show rowsOf 1 6 = [(0, 6), (0, 5), (0, 4), (0, 3), (0, 2), (0, 1), (0, 0), (1, 0), (2, 0), (3, 0), (4, 0), (5, 0), (6, 0)] from rfl]; simp only [List.all_cons, List.all_nil, Bool.and_true, node3_s7_r0, node3_s7_r1, node3_s7_r2, node3_s7_r3, node3_s7_r4, node3_s7_r5, node3_s7_r6, node3_s7_r7, node3_s7_r8, node3_s7_r9, node3_s7_r10, node3_s7_r11, node3_s7_r12])
    (by decide +kernel)

theorem node3_s8_r0 : rowOK node3 (2, 0) (0, 6) node3g8 = true := by decide +kernel

theorem node3_s8_r1 : rowOK node3 (2, 0) (0, 5) node3g8 = true := by decide +kernel

theorem node3_s8_r2 : rowOK node3 (2, 0) (0, 4) node3g8 = true := by decide +kernel

theorem node3_s8_r3 : rowOK node3 (2, 0) (0, 3) node3g8 = true := by decide +kernel

theorem node3_s8_r4 : rowOK node3 (2, 0) (0, 2) node3g8 = true := by decide +kernel

theorem node3_s8_r5 : rowOK node3 (2, 0) (0, 1) node3g8 = true := by decide +kernel

theorem node3_s8_r6 : rowOK node3 (2, 0) (0, 0) node3g8 = true := by decide +kernel

theorem node3_s8_r7 : rowOK node3 (2, 0) (1, 0) node3g8 = true := by decide +kernel

theorem node3_s8_r8 : rowOK node3 (2, 0) (2, 0) node3g8 = true := by decide +kernel

theorem node3_s8_r9 : rowOK node3 (2, 0) (3, 0) node3g8 = true := by decide +kernel

theorem node3_s8_r10 : rowOK node3 (2, 0) (4, 0) node3g8 = true := by decide +kernel

theorem node3_s8_r11 : rowOK node3 (2, 0) (5, 0) node3g8 = true := by decide +kernel

theorem node3_s8_r12 : rowOK node3 (2, 0) (6, 0) node3g8 = true := by decide +kernel

theorem node3_s8 : sliceOK node3 (2, 0) node3g8 = true :=
  slice_of_rows node3 2 node3g8 6 6 6 6 4 rfl
    (by rw [show rowsOf 2 6 = [(0, 6), (0, 5), (0, 4), (0, 3), (0, 2), (0, 1), (0, 0), (1, 0), (2, 0), (3, 0), (4, 0), (5, 0), (6, 0)] from rfl]; simp only [List.all_cons, List.all_nil, Bool.and_true, node3_s8_r0, node3_s8_r1, node3_s8_r2, node3_s8_r3, node3_s8_r4, node3_s8_r5, node3_s8_r6, node3_s8_r7, node3_s8_r8, node3_s8_r9, node3_s8_r10, node3_s8_r11, node3_s8_r12])
    (by decide +kernel)

theorem node3_s9_r0 : rowOK node3 (3, 0) (0, 6) node3g9 = true := by decide +kernel

theorem node3_s9_r1 : rowOK node3 (3, 0) (0, 5) node3g9 = true := by decide +kernel

theorem node3_s9_r2 : rowOK node3 (3, 0) (0, 4) node3g9 = true := by decide +kernel

theorem node3_s9_r3 : rowOK node3 (3, 0) (0, 3) node3g9 = true := by decide +kernel

theorem node3_s9_r4 : rowOK node3 (3, 0) (0, 2) node3g9 = true := by decide +kernel

theorem node3_s9_r5 : rowOK node3 (3, 0) (0, 1) node3g9 = true := by decide +kernel

theorem node3_s9_r6 : rowOK node3 (3, 0) (0, 0) node3g9 = true := by decide +kernel

theorem node3_s9_r7 : rowOK node3 (3, 0) (1, 0) node3g9 = true := by decide +kernel

theorem node3_s9_r8 : rowOK node3 (3, 0) (2, 0) node3g9 = true := by decide +kernel

theorem node3_s9_r9 : rowOK node3 (3, 0) (3, 0) node3g9 = true := by decide +kernel

theorem node3_s9_r10 : rowOK node3 (3, 0) (4, 0) node3g9 = true := by decide +kernel

theorem node3_s9_r11 : rowOK node3 (3, 0) (5, 0) node3g9 = true := by decide +kernel

theorem node3_s9_r12 : rowOK node3 (3, 0) (6, 0) node3g9 = true := by decide +kernel

theorem node3_s9 : sliceOK node3 (3, 0) node3g9 = true :=
  slice_of_rows node3 3 node3g9 6 6 6 6 4 rfl
    (by rw [show rowsOf 3 6 = [(0, 6), (0, 5), (0, 4), (0, 3), (0, 2), (0, 1), (0, 0), (1, 0), (2, 0), (3, 0), (4, 0), (5, 0), (6, 0)] from rfl]; simp only [List.all_cons, List.all_nil, Bool.and_true, node3_s9_r0, node3_s9_r1, node3_s9_r2, node3_s9_r3, node3_s9_r4, node3_s9_r5, node3_s9_r6, node3_s9_r7, node3_s9_r8, node3_s9_r9, node3_s9_r10, node3_s9_r11, node3_s9_r12])
    (by decide +kernel)

end Gen6.Top
