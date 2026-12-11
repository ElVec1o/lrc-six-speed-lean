import LRSpectrumFull.Sext6.Gen6.TopData.N18d
import LRSpectrumFull.Sext6.Gen6.TopAsm6

namespace Gen6.Top

set_option Elab.async false

theorem node18_s0 : sliceOK node18 (0, 5) ([] : List TChild) = true := by decide +kernel

theorem node18_s1 : sliceOK node18 (0, 4) ([] : List TChild) = true := by decide +kernel

theorem node18_s2 : sliceOK node18 (0, 3) ([] : List TChild) = true := by decide +kernel

theorem node18_s3 : sliceOK node18 (0, 2) ([] : List TChild) = true := by decide +kernel

theorem node18_s4 : sliceOK node18 (0, 1) ([] : List TChild) = true := by decide +kernel

theorem node18_s5_r5 : rowOK node18 (0, 0) (0, 0) ([] : List TChild) = true := by decide +kernel

theorem node18_s5_r6 : rowOK node18 (0, 0) (1, 0) ([] : List TChild) = true := by decide +kernel

theorem node18_s5_r7 : rowOK node18 (0, 0) (2, 0) ([] : List TChild) = true := by decide +kernel

theorem node18_s5_r8 : rowOK node18 (0, 0) (3, 0) ([] : List TChild) = true := by decide +kernel

theorem node18_s5_r9 : rowOK node18 (0, 0) (4, 0) ([] : List TChild) = true := by decide +kernel

theorem node18_s5_r10 : rowOK node18 (0, 0) (5, 0) ([] : List TChild) = true := by decide +kernel

theorem node18_s5 : sliceOK node18 (0, 0) ([] : List TChild) = true :=
  slice_of_rows node18 0 ([] : List TChild) 5 5 5 5 6 rfl
    (by rw [show rowsOf 0 5 = [(0, 0), (1, 0), (2, 0), (3, 0), (4, 0), (5, 0)] from rfl]; simp only [List.all_cons, List.all_nil, Bool.and_true, node18_s5_r5, node18_s5_r6, node18_s5_r7, node18_s5_r8, node18_s5_r9, node18_s5_r10])
    (by decide +kernel)

theorem node18_s6_r0 : rowOK node18 (1, 0) (0, 5) ([] : List TChild) = true := by decide +kernel

theorem node18_s6_r1 : rowOK node18 (1, 0) (0, 4) ([] : List TChild) = true := by decide +kernel

theorem node18_s6_r2 : rowOK node18 (1, 0) (0, 3) ([] : List TChild) = true := by decide +kernel

theorem node18_s6_r3 : rowOK node18 (1, 0) (0, 2) ([] : List TChild) = true := by decide +kernel

theorem node18_s6_r4 : rowOK node18 (1, 0) (0, 1) ([] : List TChild) = true := by decide +kernel

theorem node18_s6_r5 : rowOK node18 (1, 0) (0, 0) ([] : List TChild) = true := by decide +kernel

theorem node18_s6_r6 : rowOK node18 (1, 0) (1, 0) ([] : List TChild) = true := by decide +kernel

theorem node18_s6_r7 : rowOK node18 (1, 0) (2, 0) ([] : List TChild) = true := by decide +kernel

theorem node18_s6_r8 : rowOK node18 (1, 0) (3, 0) ([] : List TChild) = true := by decide +kernel

theorem node18_s6_r9 : rowOK node18 (1, 0) (4, 0) ([] : List TChild) = true := by decide +kernel

theorem node18_s6_r10 : rowOK node18 (1, 0) (5, 0) ([] : List TChild) = true := by decide +kernel

theorem node18_s6 : sliceOK node18 (1, 0) ([] : List TChild) = true :=
  slice_of_rows node18 1 ([] : List TChild) 5 5 5 5 6 rfl
    (by rw [show rowsOf 1 5 = [(0, 5), (0, 4), (0, 3), (0, 2), (0, 1), (0, 0), (1, 0), (2, 0), (3, 0), (4, 0), (5, 0)] from rfl]; simp only [List.all_cons, List.all_nil, Bool.and_true, node18_s6_r0, node18_s6_r1, node18_s6_r2, node18_s6_r3, node18_s6_r4, node18_s6_r5, node18_s6_r6, node18_s6_r7, node18_s6_r8, node18_s6_r9, node18_s6_r10])
    (by decide +kernel)

theorem node18_s7_r0 : rowOK node18 (2, 0) (0, 5) ([] : List TChild) = true := by decide +kernel

theorem node18_s7_r1 : rowOK node18 (2, 0) (0, 4) ([] : List TChild) = true := by decide +kernel

theorem node18_s7_r2 : rowOK node18 (2, 0) (0, 3) ([] : List TChild) = true := by decide +kernel

theorem node18_s7_r3 : rowOK node18 (2, 0) (0, 2) ([] : List TChild) = true := by decide +kernel

theorem node18_s7_r4 : rowOK node18 (2, 0) (0, 1) ([] : List TChild) = true := by decide +kernel

theorem node18_s7_r5 : rowOK node18 (2, 0) (0, 0) ([] : List TChild) = true := by decide +kernel

theorem node18_s7_r6 : rowOK node18 (2, 0) (1, 0) ([] : List TChild) = true := by decide +kernel

theorem node18_s7_r7 : rowOK node18 (2, 0) (2, 0) ([] : List TChild) = true := by decide +kernel

theorem node18_s7_r8 : rowOK node18 (2, 0) (3, 0) ([] : List TChild) = true := by decide +kernel

theorem node18_s7_r9 : rowOK node18 (2, 0) (4, 0) ([] : List TChild) = true := by decide +kernel

theorem node18_s7_r10 : rowOK node18 (2, 0) (5, 0) ([] : List TChild) = true := by decide +kernel

theorem node18_s7 : sliceOK node18 (2, 0) ([] : List TChild) = true :=
  slice_of_rows node18 2 ([] : List TChild) 5 5 5 5 6 rfl
    (by rw [show rowsOf 2 5 = [(0, 5), (0, 4), (0, 3), (0, 2), (0, 1), (0, 0), (1, 0), (2, 0), (3, 0), (4, 0), (5, 0)] from rfl]; simp only [List.all_cons, List.all_nil, Bool.and_true, node18_s7_r0, node18_s7_r1, node18_s7_r2, node18_s7_r3, node18_s7_r4, node18_s7_r5, node18_s7_r6, node18_s7_r7, node18_s7_r8, node18_s7_r9, node18_s7_r10])
    (by decide +kernel)

theorem node18_s8_r0 : rowOK node18 (3, 0) (0, 5) ([] : List TChild) = true := by decide +kernel

theorem node18_s8_r1 : rowOK node18 (3, 0) (0, 4) ([] : List TChild) = true := by decide +kernel

theorem node18_s8_r2 : rowOK node18 (3, 0) (0, 3) ([] : List TChild) = true := by decide +kernel

theorem node18_s8_r3 : rowOK node18 (3, 0) (0, 2) ([] : List TChild) = true := by decide +kernel

theorem node18_s8_r4 : rowOK node18 (3, 0) (0, 1) ([] : List TChild) = true := by decide +kernel

theorem node18_s8_r5 : rowOK node18 (3, 0) (0, 0) ([] : List TChild) = true := by decide +kernel

theorem node18_s8_r6 : rowOK node18 (3, 0) (1, 0) ([] : List TChild) = true := by decide +kernel

theorem node18_s8_r7 : rowOK node18 (3, 0) (2, 0) ([] : List TChild) = true := by decide +kernel

theorem node18_s8_r8 : rowOK node18 (3, 0) (3, 0) ([] : List TChild) = true := by decide +kernel

theorem node18_s8_r9 : rowOK node18 (3, 0) (4, 0) ([] : List TChild) = true := by decide +kernel

theorem node18_s8_r10 : rowOK node18 (3, 0) (5, 0) ([] : List TChild) = true := by decide +kernel

theorem node18_s8 : sliceOK node18 (3, 0) ([] : List TChild) = true :=
  slice_of_rows node18 3 ([] : List TChild) 5 5 5 5 6 rfl
    (by rw [show rowsOf 3 5 = [(0, 5), (0, 4), (0, 3), (0, 2), (0, 1), (0, 0), (1, 0), (2, 0), (3, 0), (4, 0), (5, 0)] from rfl]; simp only [List.all_cons, List.all_nil, Bool.and_true, node18_s8_r0, node18_s8_r1, node18_s8_r2, node18_s8_r3, node18_s8_r4, node18_s8_r5, node18_s8_r6, node18_s8_r7, node18_s8_r8, node18_s8_r9, node18_s8_r10])
    (by decide +kernel)

theorem node18_s9_r0 : rowOK node18 (4, 0) (0, 5) ([] : List TChild) = true := by decide +kernel

theorem node18_s9_r1 : rowOK node18 (4, 0) (0, 4) ([] : List TChild) = true := by decide +kernel

theorem node18_s9_r2 : rowOK node18 (4, 0) (0, 3) ([] : List TChild) = true := by decide +kernel

theorem node18_s9_r3 : rowOK node18 (4, 0) (0, 2) ([] : List TChild) = true := by decide +kernel

theorem node18_s9_r4 : rowOK node18 (4, 0) (0, 1) ([] : List TChild) = true := by decide +kernel

theorem node18_s9_r5 : rowOK node18 (4, 0) (0, 0) ([] : List TChild) = true := by decide +kernel

theorem node18_s9_r6 : rowOK node18 (4, 0) (1, 0) ([] : List TChild) = true := by decide +kernel

theorem node18_s9_r7 : rowOK node18 (4, 0) (2, 0) ([] : List TChild) = true := by decide +kernel

theorem node18_s9_r8 : rowOK node18 (4, 0) (3, 0) ([] : List TChild) = true := by decide +kernel

theorem node18_s9_r9 : rowOK node18 (4, 0) (4, 0) ([] : List TChild) = true := by decide +kernel

theorem node18_s9_r10 : rowOK node18 (4, 0) (5, 0) ([] : List TChild) = true := by decide +kernel

theorem node18_s9 : sliceOK node18 (4, 0) ([] : List TChild) = true :=
  slice_of_rows node18 4 ([] : List TChild) 5 5 5 5 6 rfl
    (by rw [show rowsOf 4 5 = [(0, 5), (0, 4), (0, 3), (0, 2), (0, 1), (0, 0), (1, 0), (2, 0), (3, 0), (4, 0), (5, 0)] from rfl]; simp only [List.all_cons, List.all_nil, Bool.and_true, node18_s9_r0, node18_s9_r1, node18_s9_r2, node18_s9_r3, node18_s9_r4, node18_s9_r5, node18_s9_r6, node18_s9_r7, node18_s9_r8, node18_s9_r9, node18_s9_r10])
    (by decide +kernel)

theorem node18_s10_r0 : rowOK node18 (5, 0) (0, 5) ([] : List TChild) = true := by decide +kernel

theorem node18_s10_r1 : rowOK node18 (5, 0) (0, 4) ([] : List TChild) = true := by decide +kernel

theorem node18_s10_r2 : rowOK node18 (5, 0) (0, 3) ([] : List TChild) = true := by decide +kernel

theorem node18_s10_r3 : rowOK node18 (5, 0) (0, 2) ([] : List TChild) = true := by decide +kernel

theorem node18_s10_r4 : rowOK node18 (5, 0) (0, 1) ([] : List TChild) = true := by decide +kernel

theorem node18_s10_r5 : rowOK node18 (5, 0) (0, 0) ([] : List TChild) = true := by decide +kernel

theorem node18_s10_r6 : rowOK node18 (5, 0) (1, 0) ([] : List TChild) = true := by decide +kernel

theorem node18_s10_r7 : rowOK node18 (5, 0) (2, 0) ([] : List TChild) = true := by decide +kernel

theorem node18_s10_r8 : rowOK node18 (5, 0) (3, 0) ([] : List TChild) = true := by decide +kernel

theorem node18_s10_r9 : rowOK node18 (5, 0) (4, 0) ([] : List TChild) = true := by decide +kernel

theorem node18_s10_r10 : rowOK node18 (5, 0) (5, 0) ([] : List TChild) = true := by decide +kernel

theorem node18_s10 : sliceOK node18 (5, 0) ([] : List TChild) = true :=
  slice_of_rows node18 5 ([] : List TChild) 5 5 5 5 6 rfl
    (by rw [show rowsOf 5 5 = [(0, 5), (0, 4), (0, 3), (0, 2), (0, 1), (0, 0), (1, 0), (2, 0), (3, 0), (4, 0), (5, 0)] from rfl]; simp only [List.all_cons, List.all_nil, Bool.and_true, node18_s10_r0, node18_s10_r1, node18_s10_r2, node18_s10_r3, node18_s10_r4, node18_s10_r5, node18_s10_r6, node18_s10_r7, node18_s10_r8, node18_s10_r9, node18_s10_r10])
    (by decide +kernel)

end Gen6.Top
