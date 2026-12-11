import LRSpectrumFull.Sext6.Gen6.TopData.N16d
import LRSpectrumFull.Sext6.Gen6.TopAsm6

namespace Gen6.Top

set_option Elab.async false

theorem node16_s10_r0 : rowOK node16 (5, 0) (0, 5) node16g10 = true := by decide +kernel

theorem node16_s10_r1 : rowOK node16 (5, 0) (0, 4) node16g10 = true := by decide +kernel

theorem node16_s10_r2 : rowOK node16 (5, 0) (0, 3) node16g10 = true := by decide +kernel

theorem node16_s10_r3 : rowOK node16 (5, 0) (0, 2) node16g10 = true := by decide +kernel

theorem node16_s10_r4 : rowOK node16 (5, 0) (0, 1) node16g10 = true := by decide +kernel

theorem node16_s10_r5 : rowOK node16 (5, 0) (0, 0) node16g10 = true := by decide +kernel

theorem node16_s10_r6 : rowOK node16 (5, 0) (1, 0) node16g10 = true := by decide +kernel

theorem node16_s10_r7 : rowOK node16 (5, 0) (2, 0) node16g10 = true := by decide +kernel

theorem node16_s10_r8 : rowOK node16 (5, 0) (3, 0) node16g10 = true := by decide +kernel

theorem node16_s10_r9 : rowOK node16 (5, 0) (4, 0) node16g10 = true := by decide +kernel

theorem node16_s10_r10 : rowOK node16 (5, 0) (5, 0) node16g10 = true := by decide +kernel

theorem node16_s10 : sliceOK node16 (5, 0) node16g10 = true :=
  slice_of_rows node16 5 node16g10 5 5 5 5 7 rfl
    (by rw [show rowsOf 5 5 = [(0, 5), (0, 4), (0, 3), (0, 2), (0, 1), (0, 0), (1, 0), (2, 0), (3, 0), (4, 0), (5, 0)] from rfl]; simp only [List.all_cons, List.all_nil, Bool.and_true, node16_s10_r0, node16_s10_r1, node16_s10_r2, node16_s10_r3, node16_s10_r4, node16_s10_r5, node16_s10_r6, node16_s10_r7, node16_s10_r8, node16_s10_r9, node16_s10_r10])
    (by decide +kernel)

end Gen6.Top
