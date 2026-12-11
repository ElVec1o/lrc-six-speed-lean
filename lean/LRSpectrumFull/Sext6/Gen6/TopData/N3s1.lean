import LRSpectrumFull.Sext6.Gen6.TopData.N3d
import LRSpectrumFull.Sext6.Gen6.TopAsm6

namespace Gen6.Top

set_option Elab.async false

theorem node3_s10_r0 : rowOK node3 (4, 0) (0, 6) node3g10 = true := by decide +kernel

theorem node3_s10_r1 : rowOK node3 (4, 0) (0, 5) node3g10 = true := by decide +kernel

theorem node3_s10_r2 : rowOK node3 (4, 0) (0, 4) node3g10 = true := by decide +kernel

theorem node3_s10_r3 : rowOK node3 (4, 0) (0, 3) node3g10 = true := by decide +kernel

theorem node3_s10_r4 : rowOK node3 (4, 0) (0, 2) node3g10 = true := by decide +kernel

theorem node3_s10_r5 : rowOK node3 (4, 0) (0, 1) node3g10 = true := by decide +kernel

theorem node3_s10_r6 : rowOK node3 (4, 0) (0, 0) node3g10 = true := by decide +kernel

theorem node3_s10_r7 : rowOK node3 (4, 0) (1, 0) node3g10 = true := by decide +kernel

theorem node3_s10_r8 : rowOK node3 (4, 0) (2, 0) node3g10 = true := by decide +kernel

theorem node3_s10_r9 : rowOK node3 (4, 0) (3, 0) node3g10 = true := by decide +kernel

theorem node3_s10_r10 : rowOK node3 (4, 0) (4, 0) node3g10 = true := by decide +kernel

theorem node3_s10_r11 : rowOK node3 (4, 0) (5, 0) node3g10 = true := by decide +kernel

theorem node3_s10_r12 : rowOK node3 (4, 0) (6, 0) node3g10 = true := by decide +kernel

theorem node3_s10 : sliceOK node3 (4, 0) node3g10 = true :=
  slice_of_rows node3 4 node3g10 6 6 6 6 4 rfl
    (by rw [show rowsOf 4 6 = [(0, 6), (0, 5), (0, 4), (0, 3), (0, 2), (0, 1), (0, 0), (1, 0), (2, 0), (3, 0), (4, 0), (5, 0), (6, 0)] from rfl]; simp only [List.all_cons, List.all_nil, Bool.and_true, node3_s10_r0, node3_s10_r1, node3_s10_r2, node3_s10_r3, node3_s10_r4, node3_s10_r5, node3_s10_r6, node3_s10_r7, node3_s10_r8, node3_s10_r9, node3_s10_r10, node3_s10_r11, node3_s10_r12])
    (by decide +kernel)

theorem node3_s11_r0 : rowOK node3 (5, 0) (0, 6) node3g11 = true := by decide +kernel

theorem node3_s11_r1 : rowOK node3 (5, 0) (0, 5) node3g11 = true := by decide +kernel

theorem node3_s11_r2 : rowOK node3 (5, 0) (0, 4) node3g11 = true := by decide +kernel

theorem node3_s11_r3 : rowOK node3 (5, 0) (0, 3) node3g11 = true := by decide +kernel

theorem node3_s11_r4 : rowOK node3 (5, 0) (0, 2) node3g11 = true := by decide +kernel

theorem node3_s11_r5 : rowOK node3 (5, 0) (0, 1) node3g11 = true := by decide +kernel

theorem node3_s11_r6 : rowOK node3 (5, 0) (0, 0) node3g11 = true := by decide +kernel

theorem node3_s11_r7 : rowOK node3 (5, 0) (1, 0) node3g11 = true := by decide +kernel

theorem node3_s11_r8 : rowOK node3 (5, 0) (2, 0) node3g11 = true := by decide +kernel

theorem node3_s11_r9 : rowOK node3 (5, 0) (3, 0) node3g11 = true := by decide +kernel

theorem node3_s11_r10 : rowOK node3 (5, 0) (4, 0) node3g11 = true := by decide +kernel

theorem node3_s11_r11 : rowOK node3 (5, 0) (5, 0) node3g11 = true := by decide +kernel

theorem node3_s11_r12 : rowOK node3 (5, 0) (6, 0) node3g11 = true := by decide +kernel

theorem node3_s11 : sliceOK node3 (5, 0) node3g11 = true :=
  slice_of_rows node3 5 node3g11 6 6 6 6 4 rfl
    (by rw [show rowsOf 5 6 = [(0, 6), (0, 5), (0, 4), (0, 3), (0, 2), (0, 1), (0, 0), (1, 0), (2, 0), (3, 0), (4, 0), (5, 0), (6, 0)] from rfl]; simp only [List.all_cons, List.all_nil, Bool.and_true, node3_s11_r0, node3_s11_r1, node3_s11_r2, node3_s11_r3, node3_s11_r4, node3_s11_r5, node3_s11_r6, node3_s11_r7, node3_s11_r8, node3_s11_r9, node3_s11_r10, node3_s11_r11, node3_s11_r12])
    (by decide +kernel)

theorem node3_s12_r0 : rowOK node3 (6, 0) (0, 6) node3g12 = true := by decide +kernel

theorem node3_s12_r1 : rowOK node3 (6, 0) (0, 5) node3g12 = true := by decide +kernel

theorem node3_s12_r2 : rowOK node3 (6, 0) (0, 4) node3g12 = true := by decide +kernel

theorem node3_s12_r3 : rowOK node3 (6, 0) (0, 3) node3g12 = true := by decide +kernel

theorem node3_s12_r4 : rowOK node3 (6, 0) (0, 2) node3g12 = true := by decide +kernel

theorem node3_s12_r5 : rowOK node3 (6, 0) (0, 1) node3g12 = true := by decide +kernel

theorem node3_s12_r6 : rowOK node3 (6, 0) (0, 0) node3g12 = true := by decide +kernel

theorem node3_s12_r7 : rowOK node3 (6, 0) (1, 0) node3g12 = true := by decide +kernel

theorem node3_s12_r8 : rowOK node3 (6, 0) (2, 0) node3g12 = true := by decide +kernel

theorem node3_s12_r9 : rowOK node3 (6, 0) (3, 0) node3g12 = true := by decide +kernel

theorem node3_s12_r10 : rowOK node3 (6, 0) (4, 0) node3g12 = true := by decide +kernel

theorem node3_s12_r11 : rowOK node3 (6, 0) (5, 0) node3g12 = true := by decide +kernel

theorem node3_s12_r12 : rowOK node3 (6, 0) (6, 0) node3g12 = true := by decide +kernel

theorem node3_s12 : sliceOK node3 (6, 0) node3g12 = true :=
  slice_of_rows node3 6 node3g12 6 6 6 6 4 rfl
    (by rw [show rowsOf 6 6 = [(0, 6), (0, 5), (0, 4), (0, 3), (0, 2), (0, 1), (0, 0), (1, 0), (2, 0), (3, 0), (4, 0), (5, 0), (6, 0)] from rfl]; simp only [List.all_cons, List.all_nil, Bool.and_true, node3_s12_r0, node3_s12_r1, node3_s12_r2, node3_s12_r3, node3_s12_r4, node3_s12_r5, node3_s12_r6, node3_s12_r7, node3_s12_r8, node3_s12_r9, node3_s12_r10, node3_s12_r11, node3_s12_r12])
    (by decide +kernel)

end Gen6.Top
