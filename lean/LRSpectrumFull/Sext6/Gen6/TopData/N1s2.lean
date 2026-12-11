import LRSpectrumFull.Sext6.Gen6.TopData.N1d
import LRSpectrumFull.Sext6.Gen6.TopAsm6

namespace Gen6.Top

set_option Elab.async false

theorem node1_s8_r0 : rowOK node1 (2, 0) (0, 6) node1g8 = true := by decide +kernel

theorem node1_s8_r1 : rowOK node1 (2, 0) (0, 5) node1g8 = true := by decide +kernel

theorem node1_s8_r2 : rowOK node1 (2, 0) (0, 4) node1g8 = true := by decide +kernel

theorem node1_s8_r3 : rowOK node1 (2, 0) (0, 3) node1g8 = true := by decide +kernel

theorem node1_s8_r4 : rowOK node1 (2, 0) (0, 2) node1g8 = true := by decide +kernel

theorem node1_s8_r5 : rowOK node1 (2, 0) (0, 1) node1g8 = true := by decide +kernel

theorem node1_s8_r6 : rowOK node1 (2, 0) (0, 0) node1g8 = true := by decide +kernel

theorem node1_s8_r7 : rowOK node1 (2, 0) (1, 0) node1g8 = true := by decide +kernel

theorem node1_s8_r8 : rowOK node1 (2, 0) (2, 0) node1g8 = true := by decide +kernel

theorem node1_s8_r9 : rowOK node1 (2, 0) (3, 0) node1g8 = true := by decide +kernel

theorem node1_s8_r10 : rowOK node1 (2, 0) (4, 0) node1g8 = true := by decide +kernel

theorem node1_s8_r11 : rowOK node1 (2, 0) (5, 0) node1g8 = true := by decide +kernel

theorem node1_s8_r12 : rowOK node1 (2, 0) (6, 0) node1g8 = true := by decide +kernel

theorem node1_s8 : sliceOK node1 (2, 0) node1g8 = true :=
  slice_of_rows node1 2 node1g8 6 6 6 8 8 rfl
    (by rw [show rowsOf 2 6 = [(0, 6), (0, 5), (0, 4), (0, 3), (0, 2), (0, 1), (0, 0), (1, 0), (2, 0), (3, 0), (4, 0), (5, 0), (6, 0)] from rfl]; simp only [List.all_cons, List.all_nil, Bool.and_true, node1_s8_r0, node1_s8_r1, node1_s8_r2, node1_s8_r3, node1_s8_r4, node1_s8_r5, node1_s8_r6, node1_s8_r7, node1_s8_r8, node1_s8_r9, node1_s8_r10, node1_s8_r11, node1_s8_r12])
    (by decide +kernel)

theorem node1_s9_r0 : rowOK node1 (3, 0) (0, 6) node1g9 = true := by decide +kernel

theorem node1_s9_r1 : rowOK node1 (3, 0) (0, 5) node1g9 = true := by decide +kernel

theorem node1_s9_r2 : rowOK node1 (3, 0) (0, 4) node1g9 = true := by decide +kernel

theorem node1_s9_r3 : rowOK node1 (3, 0) (0, 3) node1g9 = true := by decide +kernel

theorem node1_s9_r4 : rowOK node1 (3, 0) (0, 2) node1g9 = true := by decide +kernel

theorem node1_s9_r5 : rowOK node1 (3, 0) (0, 1) node1g9 = true := by decide +kernel

theorem node1_s9_r6 : rowOK node1 (3, 0) (0, 0) node1g9 = true := by decide +kernel

theorem node1_s9_r7 : rowOK node1 (3, 0) (1, 0) node1g9 = true := by decide +kernel

theorem node1_s9_r8 : rowOK node1 (3, 0) (2, 0) node1g9 = true := by decide +kernel

theorem node1_s9_r9 : rowOK node1 (3, 0) (3, 0) node1g9 = true := by decide +kernel

theorem node1_s9_r10 : rowOK node1 (3, 0) (4, 0) node1g9 = true := by decide +kernel

theorem node1_s9_r11 : rowOK node1 (3, 0) (5, 0) node1g9 = true := by decide +kernel

theorem node1_s9_r12 : rowOK node1 (3, 0) (6, 0) node1g9 = true := by decide +kernel

theorem node1_s9 : sliceOK node1 (3, 0) node1g9 = true :=
  slice_of_rows node1 3 node1g9 6 6 6 8 8 rfl
    (by rw [show rowsOf 3 6 = [(0, 6), (0, 5), (0, 4), (0, 3), (0, 2), (0, 1), (0, 0), (1, 0), (2, 0), (3, 0), (4, 0), (5, 0), (6, 0)] from rfl]; simp only [List.all_cons, List.all_nil, Bool.and_true, node1_s9_r0, node1_s9_r1, node1_s9_r2, node1_s9_r3, node1_s9_r4, node1_s9_r5, node1_s9_r6, node1_s9_r7, node1_s9_r8, node1_s9_r9, node1_s9_r10, node1_s9_r11, node1_s9_r12])
    (by decide +kernel)

theorem node1_s10_r0 : rowOK node1 (4, 0) (0, 6) node1g10 = true := by decide +kernel

theorem node1_s10_r1 : rowOK node1 (4, 0) (0, 5) node1g10 = true := by decide +kernel

theorem node1_s10_r2 : rowOK node1 (4, 0) (0, 4) node1g10 = true := by decide +kernel

theorem node1_s10_r3 : rowOK node1 (4, 0) (0, 3) node1g10 = true := by decide +kernel

theorem node1_s10_r4 : rowOK node1 (4, 0) (0, 2) node1g10 = true := by decide +kernel

theorem node1_s10_r5 : rowOK node1 (4, 0) (0, 1) node1g10 = true := by decide +kernel

theorem node1_s10_r6 : rowOK node1 (4, 0) (0, 0) node1g10 = true := by decide +kernel

theorem node1_s10_r7 : rowOK node1 (4, 0) (1, 0) node1g10 = true := by decide +kernel

theorem node1_s10_r8 : rowOK node1 (4, 0) (2, 0) node1g10 = true := by decide +kernel

theorem node1_s10_r9 : rowOK node1 (4, 0) (3, 0) node1g10 = true := by decide +kernel

theorem node1_s10_r10 : rowOK node1 (4, 0) (4, 0) node1g10 = true := by decide +kernel

theorem node1_s10_r11 : rowOK node1 (4, 0) (5, 0) node1g10 = true := by decide +kernel

theorem node1_s10_r12 : rowOK node1 (4, 0) (6, 0) node1g10 = true := by decide +kernel

theorem node1_s10 : sliceOK node1 (4, 0) node1g10 = true :=
  slice_of_rows node1 4 node1g10 6 6 6 8 8 rfl
    (by rw [show rowsOf 4 6 = [(0, 6), (0, 5), (0, 4), (0, 3), (0, 2), (0, 1), (0, 0), (1, 0), (2, 0), (3, 0), (4, 0), (5, 0), (6, 0)] from rfl]; simp only [List.all_cons, List.all_nil, Bool.and_true, node1_s10_r0, node1_s10_r1, node1_s10_r2, node1_s10_r3, node1_s10_r4, node1_s10_r5, node1_s10_r6, node1_s10_r7, node1_s10_r8, node1_s10_r9, node1_s10_r10, node1_s10_r11, node1_s10_r12])
    (by decide +kernel)

theorem node1_s11_r0 : rowOK node1 (5, 0) (0, 6) node1g11 = true := by decide +kernel

theorem node1_s11_r1 : rowOK node1 (5, 0) (0, 5) node1g11 = true := by decide +kernel

theorem node1_s11_r2 : rowOK node1 (5, 0) (0, 4) node1g11 = true := by decide +kernel

theorem node1_s11_r3 : rowOK node1 (5, 0) (0, 3) node1g11 = true := by decide +kernel

theorem node1_s11_r4 : rowOK node1 (5, 0) (0, 2) node1g11 = true := by decide +kernel

theorem node1_s11_r5 : rowOK node1 (5, 0) (0, 1) node1g11 = true := by decide +kernel

theorem node1_s11_r6 : rowOK node1 (5, 0) (0, 0) node1g11 = true := by decide +kernel

theorem node1_s11_r7 : rowOK node1 (5, 0) (1, 0) node1g11 = true := by decide +kernel

theorem node1_s11_r8 : rowOK node1 (5, 0) (2, 0) node1g11 = true := by decide +kernel

theorem node1_s11_r9 : rowOK node1 (5, 0) (3, 0) node1g11 = true := by decide +kernel

theorem node1_s11_r10 : rowOK node1 (5, 0) (4, 0) node1g11 = true := by decide +kernel

theorem node1_s11_r11 : rowOK node1 (5, 0) (5, 0) node1g11 = true := by decide +kernel

theorem node1_s11_r12 : rowOK node1 (5, 0) (6, 0) node1g11 = true := by decide +kernel

theorem node1_s11 : sliceOK node1 (5, 0) node1g11 = true :=
  slice_of_rows node1 5 node1g11 6 6 6 8 8 rfl
    (by rw [show rowsOf 5 6 = [(0, 6), (0, 5), (0, 4), (0, 3), (0, 2), (0, 1), (0, 0), (1, 0), (2, 0), (3, 0), (4, 0), (5, 0), (6, 0)] from rfl]; simp only [List.all_cons, List.all_nil, Bool.and_true, node1_s11_r0, node1_s11_r1, node1_s11_r2, node1_s11_r3, node1_s11_r4, node1_s11_r5, node1_s11_r6, node1_s11_r7, node1_s11_r8, node1_s11_r9, node1_s11_r10, node1_s11_r11, node1_s11_r12])
    (by decide +kernel)

end Gen6.Top
