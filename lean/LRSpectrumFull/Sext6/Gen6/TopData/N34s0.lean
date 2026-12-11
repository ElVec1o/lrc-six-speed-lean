import LRSpectrumFull.Sext6.Gen6.TopData.N34d
import LRSpectrumFull.Sext6.Gen6.TopAsm6

namespace Gen6.Top

set_option Elab.async false

theorem node34_s0 : sliceOK node34 (0, 3) ([] : List TChild) = true := by decide +kernel

theorem node34_s1 : sliceOK node34 (0, 2) ([] : List TChild) = true := by decide +kernel

theorem node34_s2 : sliceOK node34 (0, 1) ([] : List TChild) = true := by decide +kernel

theorem node34_s3_r3 : rowOK node34 (0, 0) (0, 0) ([] : List TChild) = true := by decide +kernel

theorem node34_s3_r4 : rowOK node34 (0, 0) (1, 0) ([] : List TChild) = true := by decide +kernel

theorem node34_s3_r5 : rowOK node34 (0, 0) (2, 0) ([] : List TChild) = true := by decide +kernel

theorem node34_s3_r6 : rowOK node34 (0, 0) (3, 0) ([] : List TChild) = true := by decide +kernel

theorem node34_s3 : sliceOK node34 (0, 0) ([] : List TChild) = true :=
  slice_of_rows node34 0 ([] : List TChild) 3 3 5 5 10 rfl
    (by rw [show rowsOf 0 3 = [(0, 0), (1, 0), (2, 0), (3, 0)] from rfl]; simp only [List.all_cons, List.all_nil, Bool.and_true, node34_s3_r3, node34_s3_r4, node34_s3_r5, node34_s3_r6])
    (by decide +kernel)

theorem node34_s4_r0 : rowOK node34 (1, 0) (0, 3) ([] : List TChild) = true := by decide +kernel

theorem node34_s4_r1 : rowOK node34 (1, 0) (0, 2) ([] : List TChild) = true := by decide +kernel

theorem node34_s4_r2 : rowOK node34 (1, 0) (0, 1) ([] : List TChild) = true := by decide +kernel

theorem node34_s4_r3 : rowOK node34 (1, 0) (0, 0) ([] : List TChild) = true := by decide +kernel

theorem node34_s4_r4 : rowOK node34 (1, 0) (1, 0) ([] : List TChild) = true := by decide +kernel

theorem node34_s4_r5 : rowOK node34 (1, 0) (2, 0) ([] : List TChild) = true := by decide +kernel

theorem node34_s4_r6 : rowOK node34 (1, 0) (3, 0) ([] : List TChild) = true := by decide +kernel

theorem node34_s4 : sliceOK node34 (1, 0) ([] : List TChild) = true :=
  slice_of_rows node34 1 ([] : List TChild) 3 3 5 5 10 rfl
    (by rw [show rowsOf 1 3 = [(0, 3), (0, 2), (0, 1), (0, 0), (1, 0), (2, 0), (3, 0)] from rfl]; simp only [List.all_cons, List.all_nil, Bool.and_true, node34_s4_r0, node34_s4_r1, node34_s4_r2, node34_s4_r3, node34_s4_r4, node34_s4_r5, node34_s4_r6])
    (by decide +kernel)

theorem node34_s5_r0 : rowOK node34 (2, 0) (0, 3) ([] : List TChild) = true := by decide +kernel

theorem node34_s5_r1 : rowOK node34 (2, 0) (0, 2) ([] : List TChild) = true := by decide +kernel

theorem node34_s5_r2 : rowOK node34 (2, 0) (0, 1) ([] : List TChild) = true := by decide +kernel

theorem node34_s5_r3 : rowOK node34 (2, 0) (0, 0) ([] : List TChild) = true := by decide +kernel

theorem node34_s5_r4 : rowOK node34 (2, 0) (1, 0) ([] : List TChild) = true := by decide +kernel

theorem node34_s5_r5 : rowOK node34 (2, 0) (2, 0) ([] : List TChild) = true := by decide +kernel

theorem node34_s5_r6 : rowOK node34 (2, 0) (3, 0) ([] : List TChild) = true := by decide +kernel

theorem node34_s5 : sliceOK node34 (2, 0) ([] : List TChild) = true :=
  slice_of_rows node34 2 ([] : List TChild) 3 3 5 5 10 rfl
    (by rw [show rowsOf 2 3 = [(0, 3), (0, 2), (0, 1), (0, 0), (1, 0), (2, 0), (3, 0)] from rfl]; simp only [List.all_cons, List.all_nil, Bool.and_true, node34_s5_r0, node34_s5_r1, node34_s5_r2, node34_s5_r3, node34_s5_r4, node34_s5_r5, node34_s5_r6])
    (by decide +kernel)

theorem node34_s6_r0 : rowOK node34 (3, 0) (0, 3) ([] : List TChild) = true := by decide +kernel

theorem node34_s6_r1 : rowOK node34 (3, 0) (0, 2) ([] : List TChild) = true := by decide +kernel

theorem node34_s6_r2 : rowOK node34 (3, 0) (0, 1) ([] : List TChild) = true := by decide +kernel

theorem node34_s6_r3 : rowOK node34 (3, 0) (0, 0) ([] : List TChild) = true := by decide +kernel

theorem node34_s6_r4 : rowOK node34 (3, 0) (1, 0) ([] : List TChild) = true := by decide +kernel

theorem node34_s6_r5 : rowOK node34 (3, 0) (2, 0) ([] : List TChild) = true := by decide +kernel

theorem node34_s6_r6 : rowOK node34 (3, 0) (3, 0) ([] : List TChild) = true := by decide +kernel

theorem node34_s6 : sliceOK node34 (3, 0) ([] : List TChild) = true :=
  slice_of_rows node34 3 ([] : List TChild) 3 3 5 5 10 rfl
    (by rw [show rowsOf 3 3 = [(0, 3), (0, 2), (0, 1), (0, 0), (1, 0), (2, 0), (3, 0)] from rfl]; simp only [List.all_cons, List.all_nil, Bool.and_true, node34_s6_r0, node34_s6_r1, node34_s6_r2, node34_s6_r3, node34_s6_r4, node34_s6_r5, node34_s6_r6])
    (by decide +kernel)

end Gen6.Top
