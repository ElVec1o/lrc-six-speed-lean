import LRSpectrumFull.Sext6.Gen6.TopData.RepH
import LRSpectrumFull.Sext6.Gen6.TopData.N3g6p0
import LRSpectrumFull.Sext6.Gen6.TopData.N3g6p1
import LRSpectrumFull.Sext6.Gen6.TopData.N3g6p2
import LRSpectrumFull.Sext6.Gen6.TopData.N3g6p3
import LRSpectrumFull.Sext6.Gen6.TopData.N3g6p4
import LRSpectrumFull.Sext6.Gen6.TopData.N3g7p0
import LRSpectrumFull.Sext6.Gen6.TopData.N3g7p1
import LRSpectrumFull.Sext6.Gen6.TopData.N3g7p2
import LRSpectrumFull.Sext6.Gen6.TopData.N3g7p3
import LRSpectrumFull.Sext6.Gen6.TopData.N3g7p4
import LRSpectrumFull.Sext6.Gen6.TopData.N3g7p5
import LRSpectrumFull.Sext6.Gen6.TopData.N3g7p6
import LRSpectrumFull.Sext6.Gen6.TopData.N3g7p7
import LRSpectrumFull.Sext6.Gen6.TopData.N3g7p8
import LRSpectrumFull.Sext6.Gen6.TopData.N3g8p0
import LRSpectrumFull.Sext6.Gen6.TopData.N3g8p1
import LRSpectrumFull.Sext6.Gen6.TopData.N3g8p2
import LRSpectrumFull.Sext6.Gen6.TopData.N3g8p3
import LRSpectrumFull.Sext6.Gen6.TopData.N3g8p4
import LRSpectrumFull.Sext6.Gen6.TopData.N3g8p5
import LRSpectrumFull.Sext6.Gen6.TopData.N3g8p6
import LRSpectrumFull.Sext6.Gen6.TopData.N3g9p0
import LRSpectrumFull.Sext6.Gen6.TopData.N3g9p1
import LRSpectrumFull.Sext6.Gen6.TopData.N3g9p2
import LRSpectrumFull.Sext6.Gen6.TopData.N3g9p3
import LRSpectrumFull.Sext6.Gen6.TopData.N3g9p4
import LRSpectrumFull.Sext6.Gen6.TopData.N3g9p5
import LRSpectrumFull.Sext6.Gen6.TopData.N3g10p0
import LRSpectrumFull.Sext6.Gen6.TopData.N3g10p1
import LRSpectrumFull.Sext6.Gen6.TopData.N3g10p2
import LRSpectrumFull.Sext6.Gen6.TopData.N3g10p3
import LRSpectrumFull.Sext6.Gen6.TopData.N3g11p0
import LRSpectrumFull.Sext6.Gen6.TopData.N3g11p1
import LRSpectrumFull.Sext6.Gen6.TopData.N3g12p0

namespace Gen6.Top

set_option Elab.async false

noncomputable def node3g6 : List TChild := node3g6p0 ++ node3g6p1 ++ node3g6p2 ++ node3g6p3 ++ node3g6p4

theorem node3g6_ok : node3g6.all (childOK1 repH [1, 1, 1, 1, 1, 0] [[-1, 1, 0, 0, 0, 0], [-1, 0, 1, 0, 0, 0], [-1, 0, 0, 1, 0, 0], [-1, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 1]]) = true := by
  simp only [node3g6, List.all_append, Bool.and_true, node3g6p0_ok, node3g6p1_ok, node3g6p2_ok, node3g6p3_ok, node3g6p4_ok]

noncomputable def node3g7 : List TChild := node3g7p0 ++ node3g7p1 ++ node3g7p2 ++ node3g7p3 ++ node3g7p4 ++ node3g7p5 ++ node3g7p6 ++ node3g7p7 ++ node3g7p8

theorem node3g7_ok : node3g7.all (childOK1 repH [1, 1, 1, 1, 1, 0] [[-1, 1, 0, 0, 0, 0], [-1, 0, 1, 0, 0, 0], [-1, 0, 0, 1, 0, 0], [-1, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 1]]) = true := by
  simp only [node3g7, List.all_append, Bool.and_true, node3g7p0_ok, node3g7p1_ok, node3g7p2_ok, node3g7p3_ok, node3g7p4_ok, node3g7p5_ok, node3g7p6_ok, node3g7p7_ok, node3g7p8_ok]

noncomputable def node3g8 : List TChild := node3g8p0 ++ node3g8p1 ++ node3g8p2 ++ node3g8p3 ++ node3g8p4 ++ node3g8p5 ++ node3g8p6

theorem node3g8_ok : node3g8.all (childOK1 repH [1, 1, 1, 1, 1, 0] [[-1, 1, 0, 0, 0, 0], [-1, 0, 1, 0, 0, 0], [-1, 0, 0, 1, 0, 0], [-1, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 1]]) = true := by
  simp only [node3g8, List.all_append, Bool.and_true, node3g8p0_ok, node3g8p1_ok, node3g8p2_ok, node3g8p3_ok, node3g8p4_ok, node3g8p5_ok, node3g8p6_ok]

noncomputable def node3g9 : List TChild := node3g9p0 ++ node3g9p1 ++ node3g9p2 ++ node3g9p3 ++ node3g9p4 ++ node3g9p5

theorem node3g9_ok : node3g9.all (childOK1 repH [1, 1, 1, 1, 1, 0] [[-1, 1, 0, 0, 0, 0], [-1, 0, 1, 0, 0, 0], [-1, 0, 0, 1, 0, 0], [-1, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 1]]) = true := by
  simp only [node3g9, List.all_append, Bool.and_true, node3g9p0_ok, node3g9p1_ok, node3g9p2_ok, node3g9p3_ok, node3g9p4_ok, node3g9p5_ok]

noncomputable def node3g10 : List TChild := node3g10p0 ++ node3g10p1 ++ node3g10p2 ++ node3g10p3

theorem node3g10_ok : node3g10.all (childOK1 repH [1, 1, 1, 1, 1, 0] [[-1, 1, 0, 0, 0, 0], [-1, 0, 1, 0, 0, 0], [-1, 0, 0, 1, 0, 0], [-1, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 1]]) = true := by
  simp only [node3g10, List.all_append, Bool.and_true, node3g10p0_ok, node3g10p1_ok, node3g10p2_ok, node3g10p3_ok]

noncomputable def node3g11 : List TChild := node3g11p0 ++ node3g11p1

theorem node3g11_ok : node3g11.all (childOK1 repH [1, 1, 1, 1, 1, 0] [[-1, 1, 0, 0, 0, 0], [-1, 0, 1, 0, 0, 0], [-1, 0, 0, 1, 0, 0], [-1, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 1]]) = true := by
  simp only [node3g11, List.all_append, Bool.and_true, node3g11p0_ok, node3g11p1_ok]

noncomputable def node3g12 : List TChild := node3g12p0

theorem node3g12_ok : node3g12.all (childOK1 repH [1, 1, 1, 1, 1, 0] [[-1, 1, 0, 0, 0, 0], [-1, 0, 1, 0, 0, 0], [-1, 0, 0, 1, 0, 0], [-1, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 1]]) = true := by
  simp only [node3g12, List.all_append, Bool.and_true, node3g12p0_ok]

noncomputable def node3 : TNode where
  h1 := [1, 1, 1, 1, 1, 0]
  b := [[-1, 1, 0, 0, 0, 0], [-1, 0, 1, 0, 0, 0], [-1, 0, 0, 1, 0, 0], [-1, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 1]]
  e := [0, 0, 0, 0, 1, 0]
  X := [[0, 0, 0, 0, 0], [1, 0, 0, 0, 0], [0, 1, 0, 0, 0], [0, 0, 1, 0, 0], [0, 0, 0, 1, 0], [0, 0, 0, 0, 1]]
  D := 5
  adj := [[4, -1, -1, -1, 0], [-1, 4, -1, -1, 0], [-1, -1, 4, -1, 0], [-1, -1, -1, 4, 0], [0, 0, 0, 0, 5]]
  wn := [4, 4, 4, 4, 4, 5]
  balls := [{ t := [439803071025, 439804269113, 439803610995, 439808344364, 628152395520], r := 280110240 }, { t := [659709874329, 659709593812, 659709684324, 659696019834, 474023832845], r := 280108802 }, { t := [458553791322, 709994600650, 709995658170, 709995645006, 659100658559], r := 225205271 }, { t := [388081897575, 388080931153, 417527250544, 617249333056, 412258102974], r := 223638453 }, { t := [378403465937, 685411249934, 378402918152, 378402713216, 411583409484], r := 213071484 }, { t := [727125350998, 727126379350, 689728369535, 427428686874, 689105933856], r := 206501435 }, { t := [727195678304, 727195544072, 389753747184, 727194810067, 407109664565], r := 206425772 }, { t := [782214922000, 453943873045, 497946312188, 782214776616, 502086443909], r := 146354023 }, { t := [732777372728, 249024400858, 249025344487, 719171703344, 256789454338], r := 71812352 }, { t := [219853367373, 219853091226, 220051567276, 219899502557, 849115359502], r := 39962239 }]
  box := [6, 6, 6, 6, 4]
  fast := ⟨[(4, 0, 0, 0), (0, 2, 0, 1), (0, 2, 0, 2), (0, 2, 0, 3), (0, 0, 0, 4), (4, 0, 1, 1), (0, 2, 1, 2), (0, 2, 1, 3), (0, 0, 1, 4), (4, 0, 2, 2), (0, 2, 2, 3), (0, 0, 2, 4), (4, 0, 3, 3), (0, 0, 3, 4), (5, 0, 4, 4)], [(0, 1), (0, 1), (0, 1), (4, 0), (0, 0)], 5, 1, 25421605883125862400, 3026418949592973312000, 75, 25, 213290478352266690560, 135, [([(439803071025, 0), (439804269113, 0), (439803610995, 0), (439808344364, 0), (628152395520, 0)], 2118467156927155200), ([(659709874329, 0), (659709593812, 0), (659709684324, 0), (659696019834, 0), (474023832845, 0)], 2118445405862630508), ([(458553791322, 0), (709994600650, 0), (709995658170, 0), (709995645006, 0), (659100658559, 0)], 1369370180326952907), ([(388081897575, 0), (388080931153, 0), (417527250544, 0), (617249333056, 0), (412258102974, 0)], 1350382256826296643), ([(378403465937, 0), (685411249934, 0), (378402918152, 0), (378402713216, 0), (411583409484, 0)], 1225785346936980912), ([(727125350998, 0), (727126379350, 0), (689728369535, 0), (427428686874, 0), (689105933856, 0)], 1151356751740599075), ([(727195678304, 0), (727195544072, 0), (389753747184, 0), (727194810067, 0), (407109664565, 0)], 1150513182336491568), ([(782214922000, 0), (453943873045, 0), (497946312188, 0), (782214776616, 0), (502086443909, 0)], 578326501303682283), ([(732777372728, 0), (249024400858, 0), (249025344487, 0), (719171703344, 0), (256789454338, 0)], 139239375293841408), ([(219853367373, 0), (219853091226, 0), (220051567276, 0), (219899502557, 0), (849115359502, 0)], 43118474739114267)], [], [[], [], [], [], []]⟩
  groups := [([] : List TChild), ([] : List TChild), ([] : List TChild), ([] : List TChild), ([] : List TChild), ([] : List TChild), node3g6, node3g7, node3g8, node3g9, node3g10, node3g11, node3g12]

theorem node3_core : (rootS node3.h1 && nodeCore node3) = true := by decide +kernel

end Gen6.Top
