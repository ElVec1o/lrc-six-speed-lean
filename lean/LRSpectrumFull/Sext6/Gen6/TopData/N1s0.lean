import LRSpectrumFull.Sext6.Gen6.TopData.N1d
import LRSpectrumFull.Sext6.Gen6.TopAsm6

namespace Gen6.Top

set_option Elab.async false

theorem node1_s0 : sliceOK node1 (0, 6) ([] : List TChild) = true := by decide +kernel

theorem node1_s1 : sliceOK node1 (0, 5) ([] : List TChild) = true := by decide +kernel

theorem node1_s2 : sliceOK node1 (0, 4) ([] : List TChild) = true := by decide +kernel

theorem node1_s3 : sliceOK node1 (0, 3) ([] : List TChild) = true := by decide +kernel

end Gen6.Top
