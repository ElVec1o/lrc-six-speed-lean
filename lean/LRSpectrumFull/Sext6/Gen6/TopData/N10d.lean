import LRSpectrumFull.Sext6.Gen6.TopData.RepH
import LRSpectrumFull.Sext6.Gen6.TopData.N10g4p0
import LRSpectrumFull.Sext6.Gen6.TopData.N10g4p1
import LRSpectrumFull.Sext6.Gen6.TopData.N10g4p2
import LRSpectrumFull.Sext6.Gen6.TopData.N10g4p3
import LRSpectrumFull.Sext6.Gen6.TopData.N10g5p0
import LRSpectrumFull.Sext6.Gen6.TopData.N10g5p1
import LRSpectrumFull.Sext6.Gen6.TopData.N10g5p2
import LRSpectrumFull.Sext6.Gen6.TopData.N10g5p3
import LRSpectrumFull.Sext6.Gen6.TopData.N10g5p4
import LRSpectrumFull.Sext6.Gen6.TopData.N10g5p5
import LRSpectrumFull.Sext6.Gen6.TopData.N10g5p6
import LRSpectrumFull.Sext6.Gen6.TopData.N10g6p0
import LRSpectrumFull.Sext6.Gen6.TopData.N10g6p1
import LRSpectrumFull.Sext6.Gen6.TopData.N10g6p2
import LRSpectrumFull.Sext6.Gen6.TopData.N10g6p3
import LRSpectrumFull.Sext6.Gen6.TopData.N10g6p4
import LRSpectrumFull.Sext6.Gen6.TopData.N10g7p0
import LRSpectrumFull.Sext6.Gen6.TopData.N10g7p1
import LRSpectrumFull.Sext6.Gen6.TopData.N10g8p0

namespace Gen6.Top

set_option Elab.async false

noncomputable def node10g4 : List TChild := node10g4p0 ++ node10g4p1 ++ node10g4p2 ++ node10g4p3

theorem node10g4_ok : node10g4.all (childOK1 repH [2, 2, 1, 0, 0, 0] [[0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 1], [1, -1, 0, 0, 0, 0], [0, 1, -2, 0, 0, 0]]) = true := by
  simp only [node10g4, List.all_append, Bool.and_true, node10g4p0_ok, node10g4p1_ok, node10g4p2_ok, node10g4p3_ok]

noncomputable def node10g5 : List TChild := node10g5p0 ++ node10g5p1 ++ node10g5p2 ++ node10g5p3 ++ node10g5p4 ++ node10g5p5 ++ node10g5p6

theorem node10g5_ok : node10g5.all (childOK1 repH [2, 2, 1, 0, 0, 0] [[0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 1], [1, -1, 0, 0, 0, 0], [0, 1, -2, 0, 0, 0]]) = true := by
  simp only [node10g5, List.all_append, Bool.and_true, node10g5p0_ok, node10g5p1_ok, node10g5p2_ok, node10g5p3_ok, node10g5p4_ok, node10g5p5_ok, node10g5p6_ok]

noncomputable def node10g6 : List TChild := node10g6p0 ++ node10g6p1 ++ node10g6p2 ++ node10g6p3 ++ node10g6p4

theorem node10g6_ok : node10g6.all (childOK1 repH [2, 2, 1, 0, 0, 0] [[0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 1], [1, -1, 0, 0, 0, 0], [0, 1, -2, 0, 0, 0]]) = true := by
  simp only [node10g6, List.all_append, Bool.and_true, node10g6p0_ok, node10g6p1_ok, node10g6p2_ok, node10g6p3_ok, node10g6p4_ok]

noncomputable def node10g7 : List TChild := node10g7p0 ++ node10g7p1

theorem node10g7_ok : node10g7.all (childOK1 repH [2, 2, 1, 0, 0, 0] [[0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 1], [1, -1, 0, 0, 0, 0], [0, 1, -2, 0, 0, 0]]) = true := by
  simp only [node10g7, List.all_append, Bool.and_true, node10g7p0_ok, node10g7p1_ok]

noncomputable def node10g8 : List TChild := node10g8p0

theorem node10g8_ok : node10g8.all (childOK1 repH [2, 2, 1, 0, 0, 0] [[0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 1], [1, -1, 0, 0, 0, 0], [0, 1, -2, 0, 0, 0]]) = true := by
  simp only [node10g8, List.all_append, Bool.and_true, node10g8p0_ok]

noncomputable def node10 : TNode where
  h1 := [2, 2, 1, 0, 0, 0]
  b := [[0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 1], [1, -1, 0, 0, 0, 0], [0, 1, -2, 0, 0, 0]]
  e := [0, 0, 1, 0, 0, 0]
  X := [[0, 0, 0, 1, 1], [0, 0, 0, 0, 1], [0, 0, 0, 0, 0], [1, 0, 0, 0, 0], [0, 1, 0, 0, 0], [0, 0, 1, 0, 0]]
  D := 9
  adj := [[9, 0, 0, 0, 0], [0, 9, 0, 0, 0], [0, 0, 9, 0, 0], [0, 0, 0, 5, 1], [0, 0, 0, 1, 2]]
  wn := [5, 5, 8, 9, 9, 9]
  balls := [{ t := [550931912001, 554195274482, 513774548931, 672615867804, 245719967733], r := 319221180 }, { t := [529186176516, 588321290957, 511071701371, 426895754877, 853791691254], r := 319221173 }, { t := [622281517117, 566462660938, 784566141703, 218058509365, 436116526191], r := 45602788 }, { t := [279397502058, 246295371179, 869225444303, 881453655059, 663395645282], r := 45602730 }, { t := [245850913223, 787359231968, 425348200907, 218058575366, 436116345926], r := 45602465 }]
  box := [4, 4, 4, 6, 9]
  fast := ⟨[(9, 0, 0, 0), (0, 0, 0, 1), (0, 0, 0, 2), (0, 0, 0, 3), (0, 0, 0, 4), (9, 0, 1, 1), (0, 0, 1, 2), (0, 0, 1, 3), (0, 0, 1, 4), (9, 0, 2, 2), (0, 0, 2, 3), (0, 0, 2, 4), (5, 0, 3, 3), (2, 0, 3, 4), (2, 0, 4, 4)], [(0, 0), (0, 0), (0, 0), (0, 2), (0, 4)], 9, 1, 33016300410431937600, 5447554109267351961600, 243, 81, 383922861034080043008, 243, [([(550931912001, 0), (554195274482, 0), (513774548931, 0), (672615867804, 0), (245719967733, 0)], 2751358367535994800), ([(529186176516, 0), (588321290957, 0), (511071701371, 0), (426895754877, 0), (853791691254, 0)], 2751358246870390083), ([(622281517117, 0), (566462660938, 0), (784566141703, 0), (218058509365, 0), (436116526191, 0)], 56149585381069488), ([(279397502058, 0), (246295371179, 0), (869225444303, 0), (881453655059, 0), (663395645282, 0)], 56149442553228300), ([(245850913223, 0), (787359231968, 0), (425348200907, 0), (218058575366, 0), (436116345926, 0)], 56148789980058075)], [], [[], [], [], [], []]⟩
  groups := [([] : List TChild), ([] : List TChild), ([] : List TChild), ([] : List TChild), node10g4, node10g5, node10g6, node10g7, node10g8]

theorem node10_core : (rootS node10.h1 && nodeCore node10) = true := by decide +kernel

end Gen6.Top
