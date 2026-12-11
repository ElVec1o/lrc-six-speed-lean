import LRSpectrumFull.Sext6.Gen6.TopData.RepH
import LRSpectrumFull.Sext6.Gen6.TopData.N5g4p0
import LRSpectrumFull.Sext6.Gen6.TopData.N5g4p1
import LRSpectrumFull.Sext6.Gen6.TopData.N5g4p2
import LRSpectrumFull.Sext6.Gen6.TopData.N5g4p3
import LRSpectrumFull.Sext6.Gen6.TopData.N5g4p4
import LRSpectrumFull.Sext6.Gen6.TopData.N5g5p0
import LRSpectrumFull.Sext6.Gen6.TopData.N5g5p1
import LRSpectrumFull.Sext6.Gen6.TopData.N5g5p2
import LRSpectrumFull.Sext6.Gen6.TopData.N5g5p3
import LRSpectrumFull.Sext6.Gen6.TopData.N5g5p4
import LRSpectrumFull.Sext6.Gen6.TopData.N5g5p5
import LRSpectrumFull.Sext6.Gen6.TopData.N5g5p6
import LRSpectrumFull.Sext6.Gen6.TopData.N5g5p7
import LRSpectrumFull.Sext6.Gen6.TopData.N5g5p8
import LRSpectrumFull.Sext6.Gen6.TopData.N5g6p0
import LRSpectrumFull.Sext6.Gen6.TopData.N5g6p1
import LRSpectrumFull.Sext6.Gen6.TopData.N5g6p2
import LRSpectrumFull.Sext6.Gen6.TopData.N5g6p3
import LRSpectrumFull.Sext6.Gen6.TopData.N5g6p4
import LRSpectrumFull.Sext6.Gen6.TopData.N5g6p5
import LRSpectrumFull.Sext6.Gen6.TopData.N5g7p0
import LRSpectrumFull.Sext6.Gen6.TopData.N5g7p1
import LRSpectrumFull.Sext6.Gen6.TopData.N5g7p2
import LRSpectrumFull.Sext6.Gen6.TopData.N5g8p0

namespace Gen6.Top

set_option Elab.async false

noncomputable def node5g4 : List TChild := node5g4p0 ++ node5g4p1 ++ node5g4p2 ++ node5g4p3 ++ node5g4p4

theorem node5g4_ok : node5g4.all (childOK1 repH [2, 1, 0, 0, 0, 0] [[0, 0, 1, 0, 0, 0], [0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 1], [1, -2, 0, 0, 0, 0]]) = true := by
  simp only [node5g4, List.all_append, Bool.and_true, node5g4p0_ok, node5g4p1_ok, node5g4p2_ok, node5g4p3_ok, node5g4p4_ok]

noncomputable def node5g5 : List TChild := node5g5p0 ++ node5g5p1 ++ node5g5p2 ++ node5g5p3 ++ node5g5p4 ++ node5g5p5 ++ node5g5p6 ++ node5g5p7 ++ node5g5p8

theorem node5g5_ok : node5g5.all (childOK1 repH [2, 1, 0, 0, 0, 0] [[0, 0, 1, 0, 0, 0], [0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 1], [1, -2, 0, 0, 0, 0]]) = true := by
  simp only [node5g5, List.all_append, Bool.and_true, node5g5p0_ok, node5g5p1_ok, node5g5p2_ok, node5g5p3_ok, node5g5p4_ok, node5g5p5_ok, node5g5p6_ok, node5g5p7_ok, node5g5p8_ok]

noncomputable def node5g6 : List TChild := node5g6p0 ++ node5g6p1 ++ node5g6p2 ++ node5g6p3 ++ node5g6p4 ++ node5g6p5

theorem node5g6_ok : node5g6.all (childOK1 repH [2, 1, 0, 0, 0, 0] [[0, 0, 1, 0, 0, 0], [0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 1], [1, -2, 0, 0, 0, 0]]) = true := by
  simp only [node5g6, List.all_append, Bool.and_true, node5g6p0_ok, node5g6p1_ok, node5g6p2_ok, node5g6p3_ok, node5g6p4_ok, node5g6p5_ok]

noncomputable def node5g7 : List TChild := node5g7p0 ++ node5g7p1 ++ node5g7p2

theorem node5g7_ok : node5g7.all (childOK1 repH [2, 1, 0, 0, 0, 0] [[0, 0, 1, 0, 0, 0], [0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 1], [1, -2, 0, 0, 0, 0]]) = true := by
  simp only [node5g7, List.all_append, Bool.and_true, node5g7p0_ok, node5g7p1_ok, node5g7p2_ok]

noncomputable def node5g8 : List TChild := node5g8p0

theorem node5g8_ok : node5g8.all (childOK1 repH [2, 1, 0, 0, 0, 0] [[0, 0, 1, 0, 0, 0], [0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 1], [1, -2, 0, 0, 0, 0]]) = true := by
  simp only [node5g8, List.all_append, Bool.and_true, node5g8p0_ok]

noncomputable def node5 : TNode where
  h1 := [2, 1, 0, 0, 0, 0]
  b := [[0, 0, 1, 0, 0, 0], [0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 1], [1, -2, 0, 0, 0, 0]]
  e := [0, 1, 0, 0, 0, 0]
  X := [[0, 0, 0, 0, 1], [0, 0, 0, 0, 0], [1, 0, 0, 0, 0], [0, 1, 0, 0, 0], [0, 0, 1, 0, 0], [0, 0, 0, 1, 0]]
  D := 5
  adj := [[5, 0, 0, 0, 0], [0, 5, 0, 0, 0], [0, 0, 5, 0, 0], [0, 0, 0, 5, 0], [0, 0, 0, 0, 1]]
  wn := [1, 4, 5, 5, 5, 5]
  balls := [{ t := [502634799599, 563575234705, 533239384381, 511845361571, 778820733937], r := 300119958 }, { t := [576700891461, 516756694541, 570182404521, 608059495205, 320690898641], r := 300119947 }]
  box := [4, 4, 4, 4, 10]
  fast := ⟨[(5, 0, 0, 0), (0, 0, 0, 1), (0, 0, 0, 2), (0, 0, 0, 3), (0, 0, 0, 4), (5, 0, 1, 1), (0, 0, 1, 2), (0, 0, 1, 3), (0, 0, 1, 4), (5, 0, 2, 2), (0, 0, 2, 3), (0, 0, 2, 4), (5, 0, 3, 3), (0, 0, 3, 4), (1, 0, 4, 4)], [(0, 0), (0, 0), (0, 0), (0, 0), (0, 2)], 5, 1, 29183324497534651536, 3026418949592973312000, 75, 25, 213290478352266690560, 135, [([(502634799599, 0), (563575234705, 0), (533239384381, 0), (511845361571, 0), (778820733937, 0)], 2431943708127887628), ([(576700891461, 0), (516756694541, 0), (570182404521, 0), (608059495205, 0), (320690898641, 0)], 2431943529856635843)], [], [[], [], [], [], []]⟩
  groups := [([] : List TChild), ([] : List TChild), ([] : List TChild), ([] : List TChild), node5g4, node5g5, node5g6, node5g7, node5g8]

theorem node5_core : (rootS node5.h1 && nodeCore node5) = true := by decide +kernel

end Gen6.Top
