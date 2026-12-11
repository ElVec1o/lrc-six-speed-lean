import LRSpectrumFull.Sext6.Gen6.TopData.N17d
import LRSpectrumFull.Sext6.Gen6.TopAsm6

namespace Gen6.Top

set_option Elab.async false

theorem node17_s9_r0 : rowOK node17 (4, 0) (0, 5) node17g9 = true := by decide +kernel

theorem node17_s9_r1 : rowOK node17 (4, 0) (0, 4) node17g9 = true := by decide +kernel

theorem node17_s9_r2 : rowOK node17 (4, 0) (0, 3) node17g9 = true := by decide +kernel

theorem node17_s9_r3 : rowOK node17 (4, 0) (0, 2) node17g9 = true := by decide +kernel

theorem node17_s9_r4 : rowOK node17 (4, 0) (0, 1) node17g9 = true := by decide +kernel

theorem node17_s9_r5 : rowOK node17 (4, 0) (0, 0) node17g9 = true := by decide +kernel

theorem node17_s9_r6 : rowOK node17 (4, 0) (1, 0) node17g9 = true := by decide +kernel

theorem node17_s9_r7 : rowOK node17 (4, 0) (2, 0) node17g9 = true := by decide +kernel

theorem node17_s9_r8 : rowOK node17 (4, 0) (3, 0) node17g9 = true := by decide +kernel

theorem node17_s9_r9 : rowOK node17 (4, 0) (4, 0) node17g9 = true := by decide +kernel

theorem node17_s9_r10 : rowOK node17 (4, 0) (5, 0) node17g9 = true := by decide +kernel

theorem node17_s9 : sliceOK node17 (4, 0) node17g9 = true :=
  slice_of_rows node17 4 node17g9 5 5 5 4 9 rfl
    (by rw [show rowsOf 4 5 = [(0, 5), (0, 4), (0, 3), (0, 2), (0, 1), (0, 0), (1, 0), (2, 0), (3, 0), (4, 0), (5, 0)] from rfl]; simp only [List.all_cons, List.all_nil, Bool.and_true, node17_s9_r0, node17_s9_r1, node17_s9_r2, node17_s9_r3, node17_s9_r4, node17_s9_r5, node17_s9_r6, node17_s9_r7, node17_s9_r8, node17_s9_r9, node17_s9_r10])
    (by decide +kernel)

theorem node17_s10_r0 : rowOK node17 (5, 0) (0, 5) node17g10 = true := by decide +kernel

theorem node17_s10_r1 : rowOK node17 (5, 0) (0, 4) node17g10 = true := by decide +kernel

theorem node17_s10_r2 : rowOK node17 (5, 0) (0, 3) node17g10 = true := by decide +kernel

theorem node17_s10_r3 : rowOK node17 (5, 0) (0, 2) node17g10 = true := by decide +kernel

theorem node17_s10_r4 : rowOK node17 (5, 0) (0, 1) node17g10 = true := by decide +kernel

theorem node17_s10_r5 : rowOK node17 (5, 0) (0, 0) node17g10 = true := by decide +kernel

theorem node17_s10_r6 : rowOK node17 (5, 0) (1, 0) node17g10 = true := by decide +kernel

theorem node17_s10_r7 : rowOK node17 (5, 0) (2, 0) node17g10 = true := by decide +kernel

theorem node17_s10_r8 : rowOK node17 (5, 0) (3, 0) node17g10 = true := by decide +kernel

theorem node17_s10_r9 : rowOK node17 (5, 0) (4, 0) node17g10 = true := by decide +kernel

theorem node17_s10_r10 : rowOK node17 (5, 0) (5, 0) node17g10 = true := by decide +kernel

theorem node17_s10 : sliceOK node17 (5, 0) node17g10 = true :=
  slice_of_rows node17 5 node17g10 5 5 5 4 9 rfl
    (by rw [show rowsOf 5 5 = [(0, 5), (0, 4), (0, 3), (0, 2), (0, 1), (0, 0), (1, 0), (2, 0), (3, 0), (4, 0), (5, 0)] from rfl]; simp only [List.all_cons, List.all_nil, Bool.and_true, node17_s10_r0, node17_s10_r1, node17_s10_r2, node17_s10_r3, node17_s10_r4, node17_s10_r5, node17_s10_r6, node17_s10_r7, node17_s10_r8, node17_s10_r9, node17_s10_r10])
    (by decide +kernel)

end Gen6.Top
