import LRSpectrumFull.Sext6.Gen6.TopData.N9d
import LRSpectrumFull.Sext6.Gen6.TopAsm6

namespace Gen6.Top

set_option Elab.async false

theorem node9_s0 : sliceOK node9 (0, 6) ([] : List TChild) = true := by decide +kernel

theorem node9_s1 : sliceOK node9 (0, 5) ([] : List TChild) = true := by decide +kernel

theorem node9_s2 : sliceOK node9 (0, 4) ([] : List TChild) = true := by decide +kernel

theorem node9_s3 : sliceOK node9 (0, 3) ([] : List TChild) = true := by decide +kernel

theorem node9_s4 : sliceOK node9 (0, 2) ([] : List TChild) = true := by decide +kernel

theorem node9_s5 : sliceOK node9 (0, 1) ([] : List TChild) = true := by decide +kernel

end Gen6.Top
