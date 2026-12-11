import LRSpectrumFull.Sext6.Gen6.TopData.N32d
import LRSpectrumFull.Sext6.Gen6.TopAsm6

namespace Gen6.Top

set_option Elab.async false

theorem node32_s0 : sliceOK node32 (0, 3) ([] : List TChild) = true := by decide +kernel

theorem node32_s1 : sliceOK node32 (0, 2) ([] : List TChild) = true := by decide +kernel

theorem node32_s2 : sliceOK node32 (0, 1) ([] : List TChild) = true := by decide +kernel

theorem node32_s3_r5 : rowOK node32 (0, 0) (0, 0) ([] : List TChild) = true := by decide +kernel

theorem node32_s3_r6 : rowOK node32 (0, 0) (1, 0) ([] : List TChild) = true := by decide +kernel

theorem node32_s3_r7 : rowOK node32 (0, 0) (2, 0) ([] : List TChild) = true := by decide +kernel

theorem node32_s3_r8 : rowOK node32 (0, 0) (3, 0) ([] : List TChild) = true := by decide +kernel

theorem node32_s3_r9 : rowOK node32 (0, 0) (4, 0) ([] : List TChild) = true := by decide +kernel

theorem node32_s3_r10 : rowOK node32 (0, 0) (5, 0) ([] : List TChild) = true := by decide +kernel

theorem node32_s3 : sliceOK node32 (0, 0) ([] : List TChild) = true :=
  slice_of_rows node32 0 ([] : List TChild) 3 5 6 5 6 rfl
    (by rw [show rowsOf 0 5 = [(0, 0), (1, 0), (2, 0), (3, 0), (4, 0), (5, 0)] from rfl]; simp only [List.all_cons, List.all_nil, Bool.and_true, node32_s3_r5, node32_s3_r6, node32_s3_r7, node32_s3_r8, node32_s3_r9, node32_s3_r10])
    (by decide +kernel)

theorem node32_s4_r0 : rowOK node32 (1, 0) (0, 5) ([] : List TChild) = true := by decide +kernel

theorem node32_s4_r1 : rowOK node32 (1, 0) (0, 4) ([] : List TChild) = true := by decide +kernel

theorem node32_s4_r2 : rowOK node32 (1, 0) (0, 3) ([] : List TChild) = true := by decide +kernel

theorem node32_s4_r3 : rowOK node32 (1, 0) (0, 2) ([] : List TChild) = true := by decide +kernel

theorem node32_s4_r4 : rowOK node32 (1, 0) (0, 1) ([] : List TChild) = true := by decide +kernel

theorem node32_s4_r5 : rowOK node32 (1, 0) (0, 0) ([] : List TChild) = true := by decide +kernel

theorem node32_s4_r6 : rowOK node32 (1, 0) (1, 0) ([] : List TChild) = true := by decide +kernel

theorem node32_s4_r7 : rowOK node32 (1, 0) (2, 0) ([] : List TChild) = true := by decide +kernel

theorem node32_s4_r8 : rowOK node32 (1, 0) (3, 0) ([] : List TChild) = true := by decide +kernel

theorem node32_s4_r9 : rowOK node32 (1, 0) (4, 0) ([] : List TChild) = true := by decide +kernel

theorem node32_s4_r10 : rowOK node32 (1, 0) (5, 0) ([] : List TChild) = true := by decide +kernel

theorem node32_s4 : sliceOK node32 (1, 0) ([] : List TChild) = true :=
  slice_of_rows node32 1 ([] : List TChild) 3 5 6 5 6 rfl
    (by rw [show rowsOf 1 5 = [(0, 5), (0, 4), (0, 3), (0, 2), (0, 1), (0, 0), (1, 0), (2, 0), (3, 0), (4, 0), (5, 0)] from rfl]; simp only [List.all_cons, List.all_nil, Bool.and_true, node32_s4_r0, node32_s4_r1, node32_s4_r2, node32_s4_r3, node32_s4_r4, node32_s4_r5, node32_s4_r6, node32_s4_r7, node32_s4_r8, node32_s4_r9, node32_s4_r10])
    (by decide +kernel)

theorem node32_s5_r0 : rowOK node32 (2, 0) (0, 5) ([] : List TChild) = true := by decide +kernel

theorem node32_s5_r1 : rowOK node32 (2, 0) (0, 4) ([] : List TChild) = true := by decide +kernel

theorem node32_s5_r2 : rowOK node32 (2, 0) (0, 3) ([] : List TChild) = true := by decide +kernel

theorem node32_s5_r3 : rowOK node32 (2, 0) (0, 2) ([] : List TChild) = true := by decide +kernel

theorem node32_s5_r4 : rowOK node32 (2, 0) (0, 1) ([] : List TChild) = true := by decide +kernel

theorem node32_s5_r5 : rowOK node32 (2, 0) (0, 0) ([] : List TChild) = true := by decide +kernel

theorem node32_s5_r6 : rowOK node32 (2, 0) (1, 0) ([] : List TChild) = true := by decide +kernel

theorem node32_s5_r7 : rowOK node32 (2, 0) (2, 0) ([] : List TChild) = true := by decide +kernel

theorem node32_s5_r8 : rowOK node32 (2, 0) (3, 0) ([] : List TChild) = true := by decide +kernel

theorem node32_s5_r9 : rowOK node32 (2, 0) (4, 0) ([] : List TChild) = true := by decide +kernel

theorem node32_s5_r10 : rowOK node32 (2, 0) (5, 0) ([] : List TChild) = true := by decide +kernel

theorem node32_s5 : sliceOK node32 (2, 0) ([] : List TChild) = true :=
  slice_of_rows node32 2 ([] : List TChild) 3 5 6 5 6 rfl
    (by rw [show rowsOf 2 5 = [(0, 5), (0, 4), (0, 3), (0, 2), (0, 1), (0, 0), (1, 0), (2, 0), (3, 0), (4, 0), (5, 0)] from rfl]; simp only [List.all_cons, List.all_nil, Bool.and_true, node32_s5_r0, node32_s5_r1, node32_s5_r2, node32_s5_r3, node32_s5_r4, node32_s5_r5, node32_s5_r6, node32_s5_r7, node32_s5_r8, node32_s5_r9, node32_s5_r10])
    (by decide +kernel)

theorem node32_s6_r0 : rowOK node32 (3, 0) (0, 5) ([] : List TChild) = true := by decide +kernel

theorem node32_s6_r1 : rowOK node32 (3, 0) (0, 4) ([] : List TChild) = true := by decide +kernel

theorem node32_s6_r2 : rowOK node32 (3, 0) (0, 3) ([] : List TChild) = true := by decide +kernel

theorem node32_s6_r3 : rowOK node32 (3, 0) (0, 2) ([] : List TChild) = true := by decide +kernel

theorem node32_s6_r4 : rowOK node32 (3, 0) (0, 1) ([] : List TChild) = true := by decide +kernel

theorem node32_s6_r5 : rowOK node32 (3, 0) (0, 0) ([] : List TChild) = true := by decide +kernel

theorem node32_s6_r6 : rowOK node32 (3, 0) (1, 0) ([] : List TChild) = true := by decide +kernel

theorem node32_s6_r7 : rowOK node32 (3, 0) (2, 0) ([] : List TChild) = true := by decide +kernel

theorem node32_s6_r8 : rowOK node32 (3, 0) (3, 0) ([] : List TChild) = true := by decide +kernel

theorem node32_s6_r9 : rowOK node32 (3, 0) (4, 0) ([] : List TChild) = true := by decide +kernel

theorem node32_s6_r10 : rowOK node32 (3, 0) (5, 0) ([] : List TChild) = true := by decide +kernel

theorem node32_s6 : sliceOK node32 (3, 0) ([] : List TChild) = true :=
  slice_of_rows node32 3 ([] : List TChild) 3 5 6 5 6 rfl
    (by rw [show rowsOf 3 5 = [(0, 5), (0, 4), (0, 3), (0, 2), (0, 1), (0, 0), (1, 0), (2, 0), (3, 0), (4, 0), (5, 0)] from rfl]; simp only [List.all_cons, List.all_nil, Bool.and_true, node32_s6_r0, node32_s6_r1, node32_s6_r2, node32_s6_r3, node32_s6_r4, node32_s6_r5, node32_s6_r6, node32_s6_r7, node32_s6_r8, node32_s6_r9, node32_s6_r10])
    (by decide +kernel)

end Gen6.Top
