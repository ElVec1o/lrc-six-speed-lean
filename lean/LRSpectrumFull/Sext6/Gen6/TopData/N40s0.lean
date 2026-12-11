import LRSpectrumFull.Sext6.Gen6.TopData.N40d
import LRSpectrumFull.Sext6.Gen6.TopAsm6

namespace Gen6.Top

set_option Elab.async false

theorem node40_s0 : sliceOK node40 (0, 3) ([] : List TChild) = true := by decide +kernel

theorem node40_s1 : sliceOK node40 (0, 2) ([] : List TChild) = true := by decide +kernel

theorem node40_s2 : sliceOK node40 (0, 1) ([] : List TChild) = true := by decide +kernel

theorem node40_s3_r3 : rowOK node40 (0, 0) (0, 0) ([] : List TChild) = true := by decide +kernel

theorem node40_s3_r4 : rowOK node40 (0, 0) (1, 0) ([] : List TChild) = true := by decide +kernel

theorem node40_s3_r5 : rowOK node40 (0, 0) (2, 0) ([] : List TChild) = true := by decide +kernel

theorem node40_s3_r6 : rowOK node40 (0, 0) (3, 0) ([] : List TChild) = true := by decide +kernel

theorem node40_s3 : sliceOK node40 (0, 0) ([] : List TChild) = true :=
  slice_of_rows node40 0 ([] : List TChild) 3 3 5 5 10 rfl
    (by rw [show rowsOf 0 3 = [(0, 0), (1, 0), (2, 0), (3, 0)] from rfl]; simp only [List.all_cons, List.all_nil, Bool.and_true, node40_s3_r3, node40_s3_r4, node40_s3_r5, node40_s3_r6])
    (by decide +kernel)

theorem node40_s4_r0 : rowOK node40 (1, 0) (0, 3) ([] : List TChild) = true := by decide +kernel

theorem node40_s4_r1 : rowOK node40 (1, 0) (0, 2) ([] : List TChild) = true := by decide +kernel

theorem node40_s4_r2 : rowOK node40 (1, 0) (0, 1) ([] : List TChild) = true := by decide +kernel

theorem node40_s4_r3 : rowOK node40 (1, 0) (0, 0) ([] : List TChild) = true := by decide +kernel

theorem node40_s4_r4 : rowOK node40 (1, 0) (1, 0) ([] : List TChild) = true := by decide +kernel

theorem node40_s4_r5 : rowOK node40 (1, 0) (2, 0) ([] : List TChild) = true := by decide +kernel

theorem node40_s4_r6 : rowOK node40 (1, 0) (3, 0) ([] : List TChild) = true := by decide +kernel

theorem node40_s4 : sliceOK node40 (1, 0) ([] : List TChild) = true :=
  slice_of_rows node40 1 ([] : List TChild) 3 3 5 5 10 rfl
    (by rw [show rowsOf 1 3 = [(0, 3), (0, 2), (0, 1), (0, 0), (1, 0), (2, 0), (3, 0)] from rfl]; simp only [List.all_cons, List.all_nil, Bool.and_true, node40_s4_r0, node40_s4_r1, node40_s4_r2, node40_s4_r3, node40_s4_r4, node40_s4_r5, node40_s4_r6])
    (by decide +kernel)

theorem node40_s5_r0 : rowOK node40 (2, 0) (0, 3) ([] : List TChild) = true := by decide +kernel

theorem node40_s5_r1 : rowOK node40 (2, 0) (0, 2) ([] : List TChild) = true := by decide +kernel

theorem node40_s5_r2 : rowOK node40 (2, 0) (0, 1) ([] : List TChild) = true := by decide +kernel

theorem node40_s5_r3 : rowOK node40 (2, 0) (0, 0) ([] : List TChild) = true := by decide +kernel

theorem node40_s5_r4 : rowOK node40 (2, 0) (1, 0) ([] : List TChild) = true := by decide +kernel

theorem node40_s5_r5 : rowOK node40 (2, 0) (2, 0) ([] : List TChild) = true := by decide +kernel

theorem node40_s5_r6 : rowOK node40 (2, 0) (3, 0) ([] : List TChild) = true := by decide +kernel

theorem node40_s5 : sliceOK node40 (2, 0) ([] : List TChild) = true :=
  slice_of_rows node40 2 ([] : List TChild) 3 3 5 5 10 rfl
    (by rw [show rowsOf 2 3 = [(0, 3), (0, 2), (0, 1), (0, 0), (1, 0), (2, 0), (3, 0)] from rfl]; simp only [List.all_cons, List.all_nil, Bool.and_true, node40_s5_r0, node40_s5_r1, node40_s5_r2, node40_s5_r3, node40_s5_r4, node40_s5_r5, node40_s5_r6])
    (by decide +kernel)

theorem node40_s6_r0 : rowOK node40 (3, 0) (0, 3) ([] : List TChild) = true := by decide +kernel

theorem node40_s6_r1 : rowOK node40 (3, 0) (0, 2) ([] : List TChild) = true := by decide +kernel

theorem node40_s6_r2 : rowOK node40 (3, 0) (0, 1) ([] : List TChild) = true := by decide +kernel

theorem node40_s6_r3 : rowOK node40 (3, 0) (0, 0) ([] : List TChild) = true := by decide +kernel

theorem node40_s6_r4 : rowOK node40 (3, 0) (1, 0) ([] : List TChild) = true := by decide +kernel

theorem node40_s6_r5 : rowOK node40 (3, 0) (2, 0) ([] : List TChild) = true := by decide +kernel

theorem node40_s6_r6 : rowOK node40 (3, 0) (3, 0) ([] : List TChild) = true := by decide +kernel

theorem node40_s6 : sliceOK node40 (3, 0) ([] : List TChild) = true :=
  slice_of_rows node40 3 ([] : List TChild) 3 3 5 5 10 rfl
    (by rw [show rowsOf 3 3 = [(0, 3), (0, 2), (0, 1), (0, 0), (1, 0), (2, 0), (3, 0)] from rfl]; simp only [List.all_cons, List.all_nil, Bool.and_true, node40_s6_r0, node40_s6_r1, node40_s6_r2, node40_s6_r3, node40_s6_r4, node40_s6_r5, node40_s6_r6])
    (by decide +kernel)

end Gen6.Top
