import LRSpectrumFull.Sext6.Gen6.TopData.N19d
import LRSpectrumFull.Sext6.Gen6.TopAsm6

namespace Gen6.Top

set_option Elab.async false

theorem node19_s0 : sliceOK node19 (0, 5) ([] : List TChild) = true := by decide +kernel

theorem node19_s1 : sliceOK node19 (0, 4) ([] : List TChild) = true := by decide +kernel

theorem node19_s2 : sliceOK node19 (0, 3) ([] : List TChild) = true := by decide +kernel

theorem node19_s3 : sliceOK node19 (0, 2) ([] : List TChild) = true := by decide +kernel

theorem node19_s4 : sliceOK node19 (0, 1) ([] : List TChild) = true := by decide +kernel

theorem node19_s5_r5 : rowOK node19 (0, 0) (0, 0) ([] : List TChild) = true := by decide +kernel

theorem node19_s5_r6 : rowOK node19 (0, 0) (1, 0) ([] : List TChild) = true := by decide +kernel

theorem node19_s5_r7 : rowOK node19 (0, 0) (2, 0) ([] : List TChild) = true := by decide +kernel

theorem node19_s5_r8 : rowOK node19 (0, 0) (3, 0) ([] : List TChild) = true := by decide +kernel

theorem node19_s5_r9 : rowOK node19 (0, 0) (4, 0) ([] : List TChild) = true := by decide +kernel

theorem node19_s5_r10 : rowOK node19 (0, 0) (5, 0) ([] : List TChild) = true := by decide +kernel

theorem node19_s5 : sliceOK node19 (0, 0) ([] : List TChild) = true :=
  slice_of_rows node19 0 ([] : List TChild) 5 5 5 5 8 rfl
    (by rw [show rowsOf 0 5 = [(0, 0), (1, 0), (2, 0), (3, 0), (4, 0), (5, 0)] from rfl]; simp only [List.all_cons, List.all_nil, Bool.and_true, node19_s5_r5, node19_s5_r6, node19_s5_r7, node19_s5_r8, node19_s5_r9, node19_s5_r10])
    (by decide +kernel)

theorem node19_s6_r0 : rowOK node19 (1, 0) (0, 5) ([] : List TChild) = true := by decide +kernel

theorem node19_s6_r1 : rowOK node19 (1, 0) (0, 4) ([] : List TChild) = true := by decide +kernel

theorem node19_s6_r2 : rowOK node19 (1, 0) (0, 3) ([] : List TChild) = true := by decide +kernel

theorem node19_s6_r3 : rowOK node19 (1, 0) (0, 2) ([] : List TChild) = true := by decide +kernel

theorem node19_s6_r4 : rowOK node19 (1, 0) (0, 1) ([] : List TChild) = true := by decide +kernel

theorem node19_s6_r5 : rowOK node19 (1, 0) (0, 0) ([] : List TChild) = true := by decide +kernel

theorem node19_s6_r6 : rowOK node19 (1, 0) (1, 0) ([] : List TChild) = true := by decide +kernel

theorem node19_s6_r7 : rowOK node19 (1, 0) (2, 0) ([] : List TChild) = true := by decide +kernel

theorem node19_s6_r8 : rowOK node19 (1, 0) (3, 0) ([] : List TChild) = true := by decide +kernel

theorem node19_s6_r9 : rowOK node19 (1, 0) (4, 0) ([] : List TChild) = true := by decide +kernel

theorem node19_s6_r10 : rowOK node19 (1, 0) (5, 0) ([] : List TChild) = true := by decide +kernel

theorem node19_s6 : sliceOK node19 (1, 0) ([] : List TChild) = true :=
  slice_of_rows node19 1 ([] : List TChild) 5 5 5 5 8 rfl
    (by rw [show rowsOf 1 5 = [(0, 5), (0, 4), (0, 3), (0, 2), (0, 1), (0, 0), (1, 0), (2, 0), (3, 0), (4, 0), (5, 0)] from rfl]; simp only [List.all_cons, List.all_nil, Bool.and_true, node19_s6_r0, node19_s6_r1, node19_s6_r2, node19_s6_r3, node19_s6_r4, node19_s6_r5, node19_s6_r6, node19_s6_r7, node19_s6_r8, node19_s6_r9, node19_s6_r10])
    (by decide +kernel)

theorem node19_s7_r0 : rowOK node19 (2, 0) (0, 5) ([] : List TChild) = true := by decide +kernel

theorem node19_s7_r1 : rowOK node19 (2, 0) (0, 4) ([] : List TChild) = true := by decide +kernel

theorem node19_s7_r2 : rowOK node19 (2, 0) (0, 3) ([] : List TChild) = true := by decide +kernel

theorem node19_s7_r3 : rowOK node19 (2, 0) (0, 2) ([] : List TChild) = true := by decide +kernel

theorem node19_s7_r4 : rowOK node19 (2, 0) (0, 1) ([] : List TChild) = true := by decide +kernel

theorem node19_s7_r5 : rowOK node19 (2, 0) (0, 0) ([] : List TChild) = true := by decide +kernel

theorem node19_s7_r6 : rowOK node19 (2, 0) (1, 0) ([] : List TChild) = true := by decide +kernel

theorem node19_s7_r7 : rowOK node19 (2, 0) (2, 0) ([] : List TChild) = true := by decide +kernel

theorem node19_s7_r8 : rowOK node19 (2, 0) (3, 0) ([] : List TChild) = true := by decide +kernel

theorem node19_s7_r9 : rowOK node19 (2, 0) (4, 0) ([] : List TChild) = true := by decide +kernel

theorem node19_s7_r10 : rowOK node19 (2, 0) (5, 0) ([] : List TChild) = true := by decide +kernel

theorem node19_s7 : sliceOK node19 (2, 0) ([] : List TChild) = true :=
  slice_of_rows node19 2 ([] : List TChild) 5 5 5 5 8 rfl
    (by rw [show rowsOf 2 5 = [(0, 5), (0, 4), (0, 3), (0, 2), (0, 1), (0, 0), (1, 0), (2, 0), (3, 0), (4, 0), (5, 0)] from rfl]; simp only [List.all_cons, List.all_nil, Bool.and_true, node19_s7_r0, node19_s7_r1, node19_s7_r2, node19_s7_r3, node19_s7_r4, node19_s7_r5, node19_s7_r6, node19_s7_r7, node19_s7_r8, node19_s7_r9, node19_s7_r10])
    (by decide +kernel)

end Gen6.Top
