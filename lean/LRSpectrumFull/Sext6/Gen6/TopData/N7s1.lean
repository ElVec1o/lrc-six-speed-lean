import LRSpectrumFull.Sext6.Gen6.TopData.N7d
import LRSpectrumFull.Sext6.Gen6.TopAsm6

namespace Gen6.Top

set_option Elab.async false

theorem node7_s8_r0 : rowOK node7 (4, 0) (0, 4) node7g8 = true := by decide +kernel

theorem node7_s8_r1 : rowOK node7 (4, 0) (0, 3) node7g8 = true := by decide +kernel

theorem node7_s8_r2 : rowOK node7 (4, 0) (0, 2) node7g8 = true := by decide +kernel

theorem node7_s8_r3 : rowOK node7 (4, 0) (0, 1) node7g8 = true := by decide +kernel

theorem node7_s8_r4 : rowOK node7 (4, 0) (0, 0) node7g8 = true := by decide +kernel

theorem node7_s8_r5 : rowOK node7 (4, 0) (1, 0) node7g8 = true := by decide +kernel

theorem node7_s8_r6 : rowOK node7 (4, 0) (2, 0) node7g8 = true := by decide +kernel

theorem node7_s8_r7 : rowOK node7 (4, 0) (3, 0) node7g8 = true := by decide +kernel

theorem node7_s8_r8 : rowOK node7 (4, 0) (4, 0) node7g8 = true := by decide +kernel

theorem node7_s8 : sliceOK node7 (4, 0) node7g8 = true :=
  slice_of_rows node7 4 node7g8 4 4 6 6 7 rfl
    (by rw [show rowsOf 4 4 = [(0, 4), (0, 3), (0, 2), (0, 1), (0, 0), (1, 0), (2, 0), (3, 0), (4, 0)] from rfl]; simp only [List.all_cons, List.all_nil, Bool.and_true, node7_s8_r0, node7_s8_r1, node7_s8_r2, node7_s8_r3, node7_s8_r4, node7_s8_r5, node7_s8_r6, node7_s8_r7, node7_s8_r8])
    (by decide +kernel)

end Gen6.Top
