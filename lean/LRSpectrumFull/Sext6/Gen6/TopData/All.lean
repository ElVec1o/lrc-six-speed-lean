import LRSpectrumFull.Sext6.Gen6.TopData.N1
import LRSpectrumFull.Sext6.Gen6.TopData.N2
import LRSpectrumFull.Sext6.Gen6.TopData.N3
import LRSpectrumFull.Sext6.Gen6.TopData.N4
import LRSpectrumFull.Sext6.Gen6.TopData.N5
import LRSpectrumFull.Sext6.Gen6.TopData.N6
import LRSpectrumFull.Sext6.Gen6.TopData.N7
import LRSpectrumFull.Sext6.Gen6.TopData.N8
import LRSpectrumFull.Sext6.Gen6.TopData.N9
import LRSpectrumFull.Sext6.Gen6.TopData.N10
import LRSpectrumFull.Sext6.Gen6.TopData.N11
import LRSpectrumFull.Sext6.Gen6.TopData.N12
import LRSpectrumFull.Sext6.Gen6.TopData.N13
import LRSpectrumFull.Sext6.Gen6.TopData.N14
import LRSpectrumFull.Sext6.Gen6.TopData.N15
import LRSpectrumFull.Sext6.Gen6.TopData.N16
import LRSpectrumFull.Sext6.Gen6.TopData.N17
import LRSpectrumFull.Sext6.Gen6.TopData.N18
import LRSpectrumFull.Sext6.Gen6.TopData.N19
import LRSpectrumFull.Sext6.Gen6.TopData.N20
import LRSpectrumFull.Sext6.Gen6.TopData.N21
import LRSpectrumFull.Sext6.Gen6.TopData.N22
import LRSpectrumFull.Sext6.Gen6.TopData.N23
import LRSpectrumFull.Sext6.Gen6.TopData.N24
import LRSpectrumFull.Sext6.Gen6.TopData.N25
import LRSpectrumFull.Sext6.Gen6.TopData.N26
import LRSpectrumFull.Sext6.Gen6.TopData.N27
import LRSpectrumFull.Sext6.Gen6.TopData.N28
import LRSpectrumFull.Sext6.Gen6.TopData.N29
import LRSpectrumFull.Sext6.Gen6.TopData.N30
import LRSpectrumFull.Sext6.Gen6.TopData.N31
import LRSpectrumFull.Sext6.Gen6.TopData.N32
import LRSpectrumFull.Sext6.Gen6.TopData.N34
import LRSpectrumFull.Sext6.Gen6.TopData.N35
import LRSpectrumFull.Sext6.Gen6.TopData.N37
import LRSpectrumFull.Sext6.Gen6.TopData.N38
import LRSpectrumFull.Sext6.Gen6.TopData.N39
import LRSpectrumFull.Sext6.Gen6.TopData.N40
import LRSpectrumFull.Sext6.Gen6.TopData.N42
import LRSpectrumFull.Sext6.Gen6.TopData.N43

namespace Gen6.Top

noncomputable def topFates : List Fate := [
  .nadm [1, 1, 0, 0, 0, 0],
  .node node1,
  .node node2,
  .node node3,
  .node node4,
  .node node5,
  .node node6,
  .node node7,
  .node node8,
  .node node9,
  .node node10,
  .node node11,
  .node node12,
  .node node13,
  .node node14,
  .node node15,
  .node node16,
  .node node17,
  .node node18,
  .node node19,
  .node node20,
  .node node21,
  .node node22,
  .node node23,
  .node node24,
  .node node25,
  .node node26,
  .node node27,
  .node node28,
  .node node29,
  .node node30,
  .node node31,
  .node node32,
  .sroot [3, 2, 2, 1, 1, 1],
  .node node34,
  .node node35,
  .sroot [3, 3, 1, 1, 0, 0],
  .node node37,
  .node node38,
  .node node39,
  .node node40,
  .sroot [4, 1, 1, 1, 1, 0],
  .node node42,
  .node node43]

theorem topFates_h1 : topFates.map fateH1 = h1Cands := by decide +kernel

theorem topFates_ok : topFates.all (fateOK repH) = true := by
  simp only [topFates, List.all_cons, List.all_nil, Bool.and_true, node1_ok, node2_ok, node3_ok, node4_ok, node5_ok, node6_ok, node7_ok, node8_ok, node9_ok, node10_ok, node11_ok, node12_ok, node13_ok, node14_ok, node15_ok, node16_ok, node17_ok, node18_ok, node19_ok, node20_ok, node21_ok, node22_ok, node23_ok, node24_ok, node25_ok, node26_ok, node27_ok, node28_ok, node29_ok, node30_ok, node31_ok, node32_ok, node34_ok, node35_ok, node37_ok, node38_ok, node39_ok, node40_ok, node42_ok, node43_ok]
  decide +kernel

end Gen6.Top
