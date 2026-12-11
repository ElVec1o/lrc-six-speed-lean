import LRSpectrumFull.Sext6.Gen6.TopData.N9d
import LRSpectrumFull.Sext6.Gen6.TopAsm6

namespace Gen6.Top

set_option Elab.async false

theorem node9_s6_r6 : rowOK node9 (0, 0) (0, 0) node9g6 = true := by decide +kernel

theorem node9_s6_r7 : rowOK node9 (0, 0) (1, 0) node9g6 = true := by decide +kernel

theorem node9_s6_r8 : rowOK node9 (0, 0) (2, 0) node9g6 = true := by decide +kernel

theorem node9_s6_r9 : rowOK node9 (0, 0) (3, 0) node9g6 = true := by decide +kernel

theorem node9_s6_r10 : rowOK node9 (0, 0) (4, 0) node9g6 = true := by decide +kernel

theorem node9_s6_r11 : rowOK node9 (0, 0) (5, 0) node9g6 = true := by decide +kernel

theorem node9_s6_r12 : rowOK node9 (0, 0) (6, 0) node9g6 = true := by decide +kernel

theorem node9_s6 : sliceOK node9 (0, 0) node9g6 = true :=
  slice_of_rows node9 0 node9g6 6 6 6 6 7 rfl
    (by rw [show rowsOf 0 6 = [(0, 0), (1, 0), (2, 0), (3, 0), (4, 0), (5, 0), (6, 0)] from rfl]; simp only [List.all_cons, List.all_nil, Bool.and_true, node9_s6_r6, node9_s6_r7, node9_s6_r8, node9_s6_r9, node9_s6_r10, node9_s6_r11, node9_s6_r12])
    (by decide +kernel)

theorem node9_s7_r0 : rowOK node9 (1, 0) (0, 6) node9g7 = true := by decide +kernel

theorem node9_s7_r1 : rowOK node9 (1, 0) (0, 5) node9g7 = true := by decide +kernel

theorem node9_s7_r2 : rowOK node9 (1, 0) (0, 4) node9g7 = true := by decide +kernel

theorem node9_s7_r3 : rowOK node9 (1, 0) (0, 3) node9g7 = true := by decide +kernel

theorem node9_s7_r4 : rowOK node9 (1, 0) (0, 2) node9g7 = true := by decide +kernel

theorem node9_s7_r5 : rowOK node9 (1, 0) (0, 1) node9g7 = true := by decide +kernel

theorem node9_s7_r6 : rowOK node9 (1, 0) (0, 0) node9g7 = true := by decide +kernel

theorem node9_s7_r7 : rowOK node9 (1, 0) (1, 0) node9g7 = true := by decide +kernel

theorem node9_s7_r8 : rowOK node9 (1, 0) (2, 0) node9g7 = true := by decide +kernel

theorem node9_s7_r9 : rowOK node9 (1, 0) (3, 0) node9g7 = true := by decide +kernel

theorem node9_s7_r10 : rowOK node9 (1, 0) (4, 0) node9g7 = true := by decide +kernel

theorem node9_s7_r11 : rowOK node9 (1, 0) (5, 0) node9g7 = true := by decide +kernel

theorem node9_s7_r12 : rowOK node9 (1, 0) (6, 0) node9g7 = true := by decide +kernel

theorem node9_s7 : sliceOK node9 (1, 0) node9g7 = true :=
  slice_of_rows node9 1 node9g7 6 6 6 6 7 rfl
    (by rw [show rowsOf 1 6 = [(0, 6), (0, 5), (0, 4), (0, 3), (0, 2), (0, 1), (0, 0), (1, 0), (2, 0), (3, 0), (4, 0), (5, 0), (6, 0)] from rfl]; simp only [List.all_cons, List.all_nil, Bool.and_true, node9_s7_r0, node9_s7_r1, node9_s7_r2, node9_s7_r3, node9_s7_r4, node9_s7_r5, node9_s7_r6, node9_s7_r7, node9_s7_r8, node9_s7_r9, node9_s7_r10, node9_s7_r11, node9_s7_r12])
    (by decide +kernel)

theorem node9_s8_r0 : rowOK node9 (2, 0) (0, 6) node9g8 = true := by decide +kernel

theorem node9_s8_r1 : rowOK node9 (2, 0) (0, 5) node9g8 = true := by decide +kernel

theorem node9_s8_r2 : rowOK node9 (2, 0) (0, 4) node9g8 = true := by decide +kernel

theorem node9_s8_r3 : rowOK node9 (2, 0) (0, 3) node9g8 = true := by decide +kernel

theorem node9_s8_r4 : rowOK node9 (2, 0) (0, 2) node9g8 = true := by decide +kernel

theorem node9_s8_r5 : rowOK node9 (2, 0) (0, 1) node9g8 = true := by decide +kernel

theorem node9_s8_r6 : rowOK node9 (2, 0) (0, 0) node9g8 = true := by decide +kernel

theorem node9_s8_r7 : rowOK node9 (2, 0) (1, 0) node9g8 = true := by decide +kernel

theorem node9_s8_r8 : rowOK node9 (2, 0) (2, 0) node9g8 = true := by decide +kernel

theorem node9_s8_r9 : rowOK node9 (2, 0) (3, 0) node9g8 = true := by decide +kernel

theorem node9_s8_r10 : rowOK node9 (2, 0) (4, 0) node9g8 = true := by decide +kernel

theorem node9_s8_r11 : rowOK node9 (2, 0) (5, 0) node9g8 = true := by decide +kernel

theorem node9_s8_r12 : rowOK node9 (2, 0) (6, 0) node9g8 = true := by decide +kernel

theorem node9_s8 : sliceOK node9 (2, 0) node9g8 = true :=
  slice_of_rows node9 2 node9g8 6 6 6 6 7 rfl
    (by rw [show rowsOf 2 6 = [(0, 6), (0, 5), (0, 4), (0, 3), (0, 2), (0, 1), (0, 0), (1, 0), (2, 0), (3, 0), (4, 0), (5, 0), (6, 0)] from rfl]; simp only [List.all_cons, List.all_nil, Bool.and_true, node9_s8_r0, node9_s8_r1, node9_s8_r2, node9_s8_r3, node9_s8_r4, node9_s8_r5, node9_s8_r6, node9_s8_r7, node9_s8_r8, node9_s8_r9, node9_s8_r10, node9_s8_r11, node9_s8_r12])
    (by decide +kernel)

theorem node9_s9_r0 : rowOK node9 (3, 0) (0, 6) node9g9 = true := by decide +kernel

theorem node9_s9_r1 : rowOK node9 (3, 0) (0, 5) node9g9 = true := by decide +kernel

theorem node9_s9_r2 : rowOK node9 (3, 0) (0, 4) node9g9 = true := by decide +kernel

theorem node9_s9_r3 : rowOK node9 (3, 0) (0, 3) node9g9 = true := by decide +kernel

theorem node9_s9_r4 : rowOK node9 (3, 0) (0, 2) node9g9 = true := by decide +kernel

theorem node9_s9_r5 : rowOK node9 (3, 0) (0, 1) node9g9 = true := by decide +kernel

theorem node9_s9_r6 : rowOK node9 (3, 0) (0, 0) node9g9 = true := by decide +kernel

theorem node9_s9_r7 : rowOK node9 (3, 0) (1, 0) node9g9 = true := by decide +kernel

theorem node9_s9_r8 : rowOK node9 (3, 0) (2, 0) node9g9 = true := by decide +kernel

theorem node9_s9_r9 : rowOK node9 (3, 0) (3, 0) node9g9 = true := by decide +kernel

theorem node9_s9_r10 : rowOK node9 (3, 0) (4, 0) node9g9 = true := by decide +kernel

theorem node9_s9_r11 : rowOK node9 (3, 0) (5, 0) node9g9 = true := by decide +kernel

theorem node9_s9_r12 : rowOK node9 (3, 0) (6, 0) node9g9 = true := by decide +kernel

theorem node9_s9 : sliceOK node9 (3, 0) node9g9 = true :=
  slice_of_rows node9 3 node9g9 6 6 6 6 7 rfl
    (by rw [show rowsOf 3 6 = [(0, 6), (0, 5), (0, 4), (0, 3), (0, 2), (0, 1), (0, 0), (1, 0), (2, 0), (3, 0), (4, 0), (5, 0), (6, 0)] from rfl]; simp only [List.all_cons, List.all_nil, Bool.and_true, node9_s9_r0, node9_s9_r1, node9_s9_r2, node9_s9_r3, node9_s9_r4, node9_s9_r5, node9_s9_r6, node9_s9_r7, node9_s9_r8, node9_s9_r9, node9_s9_r10, node9_s9_r11, node9_s9_r12])
    (by decide +kernel)

theorem node9_s10_r0 : rowOK node9 (4, 0) (0, 6) node9g10 = true := by decide +kernel

theorem node9_s10_r1 : rowOK node9 (4, 0) (0, 5) node9g10 = true := by decide +kernel

theorem node9_s10_r2 : rowOK node9 (4, 0) (0, 4) node9g10 = true := by decide +kernel

theorem node9_s10_r3 : rowOK node9 (4, 0) (0, 3) node9g10 = true := by decide +kernel

theorem node9_s10_r4 : rowOK node9 (4, 0) (0, 2) node9g10 = true := by decide +kernel

theorem node9_s10_r5 : rowOK node9 (4, 0) (0, 1) node9g10 = true := by decide +kernel

theorem node9_s10_r6 : rowOK node9 (4, 0) (0, 0) node9g10 = true := by decide +kernel

theorem node9_s10_r7 : rowOK node9 (4, 0) (1, 0) node9g10 = true := by decide +kernel

theorem node9_s10_r8 : rowOK node9 (4, 0) (2, 0) node9g10 = true := by decide +kernel

theorem node9_s10_r9 : rowOK node9 (4, 0) (3, 0) node9g10 = true := by decide +kernel

theorem node9_s10_r10 : rowOK node9 (4, 0) (4, 0) node9g10 = true := by decide +kernel

theorem node9_s10_r11 : rowOK node9 (4, 0) (5, 0) node9g10 = true := by decide +kernel

theorem node9_s10_r12 : rowOK node9 (4, 0) (6, 0) node9g10 = true := by decide +kernel

theorem node9_s10 : sliceOK node9 (4, 0) node9g10 = true :=
  slice_of_rows node9 4 node9g10 6 6 6 6 7 rfl
    (by rw [show rowsOf 4 6 = [(0, 6), (0, 5), (0, 4), (0, 3), (0, 2), (0, 1), (0, 0), (1, 0), (2, 0), (3, 0), (4, 0), (5, 0), (6, 0)] from rfl]; simp only [List.all_cons, List.all_nil, Bool.and_true, node9_s10_r0, node9_s10_r1, node9_s10_r2, node9_s10_r3, node9_s10_r4, node9_s10_r5, node9_s10_r6, node9_s10_r7, node9_s10_r8, node9_s10_r9, node9_s10_r10, node9_s10_r11, node9_s10_r12])
    (by decide +kernel)

theorem node9_s11_r0 : rowOK node9 (5, 0) (0, 6) node9g11 = true := by decide +kernel

theorem node9_s11_r1 : rowOK node9 (5, 0) (0, 5) node9g11 = true := by decide +kernel

theorem node9_s11_r2 : rowOK node9 (5, 0) (0, 4) node9g11 = true := by decide +kernel

theorem node9_s11_r3 : rowOK node9 (5, 0) (0, 3) node9g11 = true := by decide +kernel

theorem node9_s11_r4 : rowOK node9 (5, 0) (0, 2) node9g11 = true := by decide +kernel

theorem node9_s11_r5 : rowOK node9 (5, 0) (0, 1) node9g11 = true := by decide +kernel

theorem node9_s11_r6 : rowOK node9 (5, 0) (0, 0) node9g11 = true := by decide +kernel

theorem node9_s11_r7 : rowOK node9 (5, 0) (1, 0) node9g11 = true := by decide +kernel

theorem node9_s11_r8 : rowOK node9 (5, 0) (2, 0) node9g11 = true := by decide +kernel

theorem node9_s11_r9 : rowOK node9 (5, 0) (3, 0) node9g11 = true := by decide +kernel

theorem node9_s11_r10 : rowOK node9 (5, 0) (4, 0) node9g11 = true := by decide +kernel

theorem node9_s11_r11 : rowOK node9 (5, 0) (5, 0) node9g11 = true := by decide +kernel

theorem node9_s11_r12 : rowOK node9 (5, 0) (6, 0) node9g11 = true := by decide +kernel

theorem node9_s11 : sliceOK node9 (5, 0) node9g11 = true :=
  slice_of_rows node9 5 node9g11 6 6 6 6 7 rfl
    (by rw [show rowsOf 5 6 = [(0, 6), (0, 5), (0, 4), (0, 3), (0, 2), (0, 1), (0, 0), (1, 0), (2, 0), (3, 0), (4, 0), (5, 0), (6, 0)] from rfl]; simp only [List.all_cons, List.all_nil, Bool.and_true, node9_s11_r0, node9_s11_r1, node9_s11_r2, node9_s11_r3, node9_s11_r4, node9_s11_r5, node9_s11_r6, node9_s11_r7, node9_s11_r8, node9_s11_r9, node9_s11_r10, node9_s11_r11, node9_s11_r12])
    (by decide +kernel)

end Gen6.Top
