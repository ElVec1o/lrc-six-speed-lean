import LRSpectrumFull.Sext6.Gen6.TopData.N29d
import LRSpectrumFull.Sext6.Gen6.TopAsm6

namespace Gen6.Top

set_option Elab.async false

theorem node29_s9_r0 : rowOK node29 (4, 0) (0, 5) node29g9 = true := by decide +kernel

theorem node29_s9_r1 : rowOK node29 (4, 0) (0, 4) node29g9 = true := by decide +kernel

theorem node29_s9_r2 : rowOK node29 (4, 0) (0, 3) node29g9 = true := by decide +kernel

theorem node29_s9_r3 : rowOK node29 (4, 0) (0, 2) node29g9 = true := by decide +kernel

theorem node29_s9_r4 : rowOK node29 (4, 0) (0, 1) node29g9 = true := by decide +kernel

theorem node29_s9_r5 : rowOK node29 (4, 0) (0, 0) node29g9 = true := by decide +kernel

theorem node29_s9_r6 : rowOK node29 (4, 0) (1, 0) node29g9 = true := by decide +kernel

theorem node29_s9_r7 : rowOK node29 (4, 0) (2, 0) node29g9 = true := by decide +kernel

theorem node29_s9_r8 : rowOK node29 (4, 0) (3, 0) node29g9 = true := by decide +kernel

theorem node29_s9_r9 : rowOK node29 (4, 0) (4, 0) node29g9 = true := by decide +kernel

theorem node29_s9_r10 : rowOK node29 (4, 0) (5, 0) node29g9 = true := by decide +kernel

theorem node29_s9 : sliceOK node29 (4, 0) node29g9 = true :=
  slice_of_rows node29 4 node29g9 5 5 5 6 6 rfl
    (by rw [show rowsOf 4 5 = [(0, 5), (0, 4), (0, 3), (0, 2), (0, 1), (0, 0), (1, 0), (2, 0), (3, 0), (4, 0), (5, 0)] from rfl]; simp only [List.all_cons, List.all_nil, Bool.and_true, node29_s9_r0, node29_s9_r1, node29_s9_r2, node29_s9_r3, node29_s9_r4, node29_s9_r5, node29_s9_r6, node29_s9_r7, node29_s9_r8, node29_s9_r9, node29_s9_r10])
    (by decide +kernel)

theorem node29_s10_r0 : rowOK node29 (5, 0) (0, 5) node29g10 = true := by decide +kernel

theorem node29_s10_r1 : rowOK node29 (5, 0) (0, 4) node29g10 = true := by decide +kernel

theorem node29_s10_r2 : rowOK node29 (5, 0) (0, 3) node29g10 = true := by decide +kernel

theorem node29_s10_r3 : rowOK node29 (5, 0) (0, 2) node29g10 = true := by decide +kernel

theorem node29_s10_r4 : rowOK node29 (5, 0) (0, 1) node29g10 = true := by decide +kernel

theorem node29_s10_r5 : rowOK node29 (5, 0) (0, 0) node29g10 = true := by decide +kernel

theorem node29_s10_r6 : rowOK node29 (5, 0) (1, 0) node29g10 = true := by decide +kernel

theorem node29_s10_r7 : rowOK node29 (5, 0) (2, 0) node29g10 = true := by decide +kernel

theorem node29_s10_r8 : rowOK node29 (5, 0) (3, 0) node29g10 = true := by decide +kernel

theorem node29_s10_r9 : rowOK node29 (5, 0) (4, 0) node29g10 = true := by decide +kernel

theorem node29_s10_r10 : rowOK node29 (5, 0) (5, 0) node29g10 = true := by decide +kernel

theorem node29_s10 : sliceOK node29 (5, 0) node29g10 = true :=
  slice_of_rows node29 5 node29g10 5 5 5 6 6 rfl
    (by rw [show rowsOf 5 5 = [(0, 5), (0, 4), (0, 3), (0, 2), (0, 1), (0, 0), (1, 0), (2, 0), (3, 0), (4, 0), (5, 0)] from rfl]; simp only [List.all_cons, List.all_nil, Bool.and_true, node29_s10_r0, node29_s10_r1, node29_s10_r2, node29_s10_r3, node29_s10_r4, node29_s10_r5, node29_s10_r6, node29_s10_r7, node29_s10_r8, node29_s10_r9, node29_s10_r10])
    (by decide +kernel)

end Gen6.Top
