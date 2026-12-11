import LRSpectrumFull.Sext6.Gen6.TopData.N35d
import LRSpectrumFull.Sext6.Gen6.TopAsm6

namespace Gen6.Top

set_option Elab.async false

theorem node35_s0 : sliceOK node35 (0, 3) ([] : List TChild) = true := by decide +kernel

theorem node35_s1 : sliceOK node35 (0, 2) ([] : List TChild) = true := by decide +kernel

theorem node35_s2 : sliceOK node35 (0, 1) ([] : List TChild) = true := by decide +kernel

theorem node35_s3_r3 : rowOK node35 (0, 0) (0, 0) ([] : List TChild) = true := by decide +kernel

theorem node35_s3_r4 : rowOK node35 (0, 0) (1, 0) ([] : List TChild) = true := by decide +kernel

theorem node35_s3_r5 : rowOK node35 (0, 0) (2, 0) ([] : List TChild) = true := by decide +kernel

theorem node35_s3_r6 : rowOK node35 (0, 0) (3, 0) ([] : List TChild) = true := by decide +kernel

theorem node35_s3 : sliceOK node35 (0, 0) ([] : List TChild) = true :=
  slice_of_rows node35 0 ([] : List TChild) 3 3 3 5 12 rfl
    (by rw [show rowsOf 0 3 = [(0, 0), (1, 0), (2, 0), (3, 0)] from rfl]; simp only [List.all_cons, List.all_nil, Bool.and_true, node35_s3_r3, node35_s3_r4, node35_s3_r5, node35_s3_r6])
    (by decide +kernel)

theorem node35_s4_r0 : rowOK node35 (1, 0) (0, 3) ([] : List TChild) = true := by decide +kernel

theorem node35_s4_r1 : rowOK node35 (1, 0) (0, 2) ([] : List TChild) = true := by decide +kernel

theorem node35_s4_r2 : rowOK node35 (1, 0) (0, 1) ([] : List TChild) = true := by decide +kernel

theorem node35_s4_r3 : rowOK node35 (1, 0) (0, 0) ([] : List TChild) = true := by decide +kernel

theorem node35_s4_r4 : rowOK node35 (1, 0) (1, 0) ([] : List TChild) = true := by decide +kernel

theorem node35_s4_r5 : rowOK node35 (1, 0) (2, 0) ([] : List TChild) = true := by decide +kernel

theorem node35_s4_r6 : rowOK node35 (1, 0) (3, 0) ([] : List TChild) = true := by decide +kernel

theorem node35_s4 : sliceOK node35 (1, 0) ([] : List TChild) = true :=
  slice_of_rows node35 1 ([] : List TChild) 3 3 3 5 12 rfl
    (by rw [show rowsOf 1 3 = [(0, 3), (0, 2), (0, 1), (0, 0), (1, 0), (2, 0), (3, 0)] from rfl]; simp only [List.all_cons, List.all_nil, Bool.and_true, node35_s4_r0, node35_s4_r1, node35_s4_r2, node35_s4_r3, node35_s4_r4, node35_s4_r5, node35_s4_r6])
    (by decide +kernel)

theorem node35_s5_r0 : rowOK node35 (2, 0) (0, 3) ([] : List TChild) = true := by decide +kernel

theorem node35_s5_r1 : rowOK node35 (2, 0) (0, 2) ([] : List TChild) = true := by decide +kernel

theorem node35_s5_r2 : rowOK node35 (2, 0) (0, 1) ([] : List TChild) = true := by decide +kernel

theorem node35_s5_r3 : rowOK node35 (2, 0) (0, 0) ([] : List TChild) = true := by decide +kernel

theorem node35_s5_r4 : rowOK node35 (2, 0) (1, 0) ([] : List TChild) = true := by decide +kernel

theorem node35_s5_r5 : rowOK node35 (2, 0) (2, 0) ([] : List TChild) = true := by decide +kernel

theorem node35_s5_r6 : rowOK node35 (2, 0) (3, 0) ([] : List TChild) = true := by decide +kernel

theorem node35_s5 : sliceOK node35 (2, 0) ([] : List TChild) = true :=
  slice_of_rows node35 2 ([] : List TChild) 3 3 3 5 12 rfl
    (by rw [show rowsOf 2 3 = [(0, 3), (0, 2), (0, 1), (0, 0), (1, 0), (2, 0), (3, 0)] from rfl]; simp only [List.all_cons, List.all_nil, Bool.and_true, node35_s5_r0, node35_s5_r1, node35_s5_r2, node35_s5_r3, node35_s5_r4, node35_s5_r5, node35_s5_r6])
    (by decide +kernel)

theorem node35_s6_r0 : rowOK node35 (3, 0) (0, 3) ([] : List TChild) = true := by decide +kernel

theorem node35_s6_r1 : rowOK node35 (3, 0) (0, 2) ([] : List TChild) = true := by decide +kernel

theorem node35_s6_r2 : rowOK node35 (3, 0) (0, 1) ([] : List TChild) = true := by decide +kernel

theorem node35_s6_r3 : rowOK node35 (3, 0) (0, 0) ([] : List TChild) = true := by decide +kernel

theorem node35_s6_r4 : rowOK node35 (3, 0) (1, 0) ([] : List TChild) = true := by decide +kernel

theorem node35_s6_r5 : rowOK node35 (3, 0) (2, 0) ([] : List TChild) = true := by decide +kernel

theorem node35_s6_r6 : rowOK node35 (3, 0) (3, 0) ([] : List TChild) = true := by decide +kernel

theorem node35_s6 : sliceOK node35 (3, 0) ([] : List TChild) = true :=
  slice_of_rows node35 3 ([] : List TChild) 3 3 3 5 12 rfl
    (by rw [show rowsOf 3 3 = [(0, 3), (0, 2), (0, 1), (0, 0), (1, 0), (2, 0), (3, 0)] from rfl]; simp only [List.all_cons, List.all_nil, Bool.and_true, node35_s6_r0, node35_s6_r1, node35_s6_r2, node35_s6_r3, node35_s6_r4, node35_s6_r5, node35_s6_r6])
    (by decide +kernel)

end Gen6.Top
