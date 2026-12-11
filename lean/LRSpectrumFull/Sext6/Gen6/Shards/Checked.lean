import LRSpectrumFull.Sext6.Gen6.TopData.All
import LRSpectrumFull.Sext6.Gen6.SealBridge6
import LRSpectrumFull.Sext6.Gen6.Shards.G00
import LRSpectrumFull.Sext6.Gen6.Shards.G01
import LRSpectrumFull.Sext6.Gen6.Shards.G02
import LRSpectrumFull.Sext6.Gen6.Shards.G03
import LRSpectrumFull.Sext6.Gen6.Shards.G04
import LRSpectrumFull.Sext6.Gen6.Shards.G05
import LRSpectrumFull.Sext6.Gen6.Shards.G06
import LRSpectrumFull.Sext6.Gen6.Shards.G07
import LRSpectrumFull.Sext6.Gen6.Shards.G08
import LRSpectrumFull.Sext6.Gen6.Shards.G09
import LRSpectrumFull.Sext6.Gen6.Shards.G10
import LRSpectrumFull.Sext6.Gen6.Shards.G11
import LRSpectrumFull.Sext6.Gen6.Shards.G12
import LRSpectrumFull.Sext6.Gen6.Shards.G13

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

namespace Gen6

theorem checked6F : Checked6F kidExtra6 :=
  checked6F_of Top.repH Top.topFates Top.topFates_h1 Top.topFates_ok
    (doneF_append (doneF_append (doneF_append (doneF_append (doneF_append (doneF_append (doneF_append (doneF_append (doneF_append (doneF_append (doneF_append (doneF_append (doneF_append g00 g01) g02) g03) g04) g05) g06) g07) g08) g09) g10) g11) g12) g13)

/-- the kernel side of the six-speed classification (interface `Checked6`, FableP/Sealed.lean) -/
theorem checked6 : Checked6 kidExtra6 := checked6_of_F checked6F

end Gen6
