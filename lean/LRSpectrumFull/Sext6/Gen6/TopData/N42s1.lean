import LRSpectrumFull.Sext6.Gen6.TopData.N42d
import LRSpectrumFull.Sext6.Gen6.TopAsm6

namespace Gen6.Top

set_option Elab.async false

theorem node42_s8_r0 : rowOK node42 (3, 0) (0, 5) ([] : List TChild) = true := by decide +kernel

theorem node42_s8_r1 : rowOK node42 (3, 0) (0, 4) ([] : List TChild) = true := by decide +kernel

theorem node42_s8_r2 : rowOK node42 (3, 0) (0, 3) ([] : List TChild) = true := by decide +kernel

theorem node42_s8_r3 : rowOK node42 (3, 0) (0, 2) ([] : List TChild) = true := by decide +kernel

theorem node42_s8_r4 : rowOK node42 (3, 0) (0, 1) ([] : List TChild) = true := by decide +kernel

theorem node42_s8_r5 : rowOK node42 (3, 0) (0, 0) ([] : List TChild) = true := by decide +kernel

theorem node42_s8_r6 : rowOK node42 (3, 0) (1, 0) ([] : List TChild) = true := by decide +kernel

theorem node42_s8_r7 : rowOK node42 (3, 0) (2, 0) ([] : List TChild) = true := by decide +kernel

theorem node42_s8_r8 : rowOK node42 (3, 0) (3, 0) ([] : List TChild) = true := by decide +kernel

theorem node42_s8_r9 : rowOK node42 (3, 0) (4, 0) ([] : List TChild) = true := by decide +kernel

theorem node42_s8_r10 : rowOK node42 (3, 0) (5, 0) ([] : List TChild) = true := by decide +kernel

theorem node42_s8 : sliceOK node42 (3, 0) ([] : List TChild) = true :=
  slice_of_rows node42 3 ([] : List TChild) 5 5 5 5 8 rfl
    (by rw [show rowsOf 3 5 = [(0, 5), (0, 4), (0, 3), (0, 2), (0, 1), (0, 0), (1, 0), (2, 0), (3, 0), (4, 0), (5, 0)] from rfl]; simp only [List.all_cons, List.all_nil, Bool.and_true, node42_s8_r0, node42_s8_r1, node42_s8_r2, node42_s8_r3, node42_s8_r4, node42_s8_r5, node42_s8_r6, node42_s8_r7, node42_s8_r8, node42_s8_r9, node42_s8_r10])
    (by decide +kernel)

theorem node42_s9_r0 : rowOK node42 (4, 0) (0, 5) ([] : List TChild) = true := by decide +kernel

theorem node42_s9_r1 : rowOK node42 (4, 0) (0, 4) ([] : List TChild) = true := by decide +kernel

theorem node42_s9_r2 : rowOK node42 (4, 0) (0, 3) ([] : List TChild) = true := by decide +kernel

theorem node42_s9_r3 : rowOK node42 (4, 0) (0, 2) ([] : List TChild) = true := by decide +kernel

theorem node42_s9_r4 : rowOK node42 (4, 0) (0, 1) ([] : List TChild) = true := by decide +kernel

theorem node42_s9_r5 : rowOK node42 (4, 0) (0, 0) ([] : List TChild) = true := by decide +kernel

theorem node42_s9_r6 : rowOK node42 (4, 0) (1, 0) ([] : List TChild) = true := by decide +kernel

theorem node42_s9_r7 : rowOK node42 (4, 0) (2, 0) ([] : List TChild) = true := by decide +kernel

theorem node42_s9_r8 : rowOK node42 (4, 0) (3, 0) ([] : List TChild) = true := by decide +kernel

theorem node42_s9_r9 : rowOK node42 (4, 0) (4, 0) ([] : List TChild) = true := by decide +kernel

theorem node42_s9_r10 : rowOK node42 (4, 0) (5, 0) ([] : List TChild) = true := by decide +kernel

theorem node42_s9 : sliceOK node42 (4, 0) ([] : List TChild) = true :=
  slice_of_rows node42 4 ([] : List TChild) 5 5 5 5 8 rfl
    (by rw [show rowsOf 4 5 = [(0, 5), (0, 4), (0, 3), (0, 2), (0, 1), (0, 0), (1, 0), (2, 0), (3, 0), (4, 0), (5, 0)] from rfl]; simp only [List.all_cons, List.all_nil, Bool.and_true, node42_s9_r0, node42_s9_r1, node42_s9_r2, node42_s9_r3, node42_s9_r4, node42_s9_r5, node42_s9_r6, node42_s9_r7, node42_s9_r8, node42_s9_r9, node42_s9_r10])
    (by decide +kernel)

theorem node42_s10_r0 : rowOK node42 (5, 0) (0, 5) ([] : List TChild) = true := by decide +kernel

theorem node42_s10_r1 : rowOK node42 (5, 0) (0, 4) ([] : List TChild) = true := by decide +kernel

theorem node42_s10_r2 : rowOK node42 (5, 0) (0, 3) ([] : List TChild) = true := by decide +kernel

theorem node42_s10_r3 : rowOK node42 (5, 0) (0, 2) ([] : List TChild) = true := by decide +kernel

theorem node42_s10_r4 : rowOK node42 (5, 0) (0, 1) ([] : List TChild) = true := by decide +kernel

theorem node42_s10_r5 : rowOK node42 (5, 0) (0, 0) ([] : List TChild) = true := by decide +kernel

theorem node42_s10_r6 : rowOK node42 (5, 0) (1, 0) ([] : List TChild) = true := by decide +kernel

theorem node42_s10_r7 : rowOK node42 (5, 0) (2, 0) ([] : List TChild) = true := by decide +kernel

theorem node42_s10_r8 : rowOK node42 (5, 0) (3, 0) ([] : List TChild) = true := by decide +kernel

theorem node42_s10_r9 : rowOK node42 (5, 0) (4, 0) ([] : List TChild) = true := by decide +kernel

theorem node42_s10_r10 : rowOK node42 (5, 0) (5, 0) ([] : List TChild) = true := by decide +kernel

theorem node42_s10 : sliceOK node42 (5, 0) ([] : List TChild) = true :=
  slice_of_rows node42 5 ([] : List TChild) 5 5 5 5 8 rfl
    (by rw [show rowsOf 5 5 = [(0, 5), (0, 4), (0, 3), (0, 2), (0, 1), (0, 0), (1, 0), (2, 0), (3, 0), (4, 0), (5, 0)] from rfl]; simp only [List.all_cons, List.all_nil, Bool.and_true, node42_s10_r0, node42_s10_r1, node42_s10_r2, node42_s10_r3, node42_s10_r4, node42_s10_r5, node42_s10_r6, node42_s10_r7, node42_s10_r8, node42_s10_r9, node42_s10_r10])
    (by decide +kernel)

end Gen6.Top
