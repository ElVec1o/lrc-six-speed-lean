import LRSpectrumFull.Sext6.Gen6.TopData.RepH
import LRSpectrumFull.Sext6.Gen6.TopData.N7g4p0
import LRSpectrumFull.Sext6.Gen6.TopData.N7g4p1
import LRSpectrumFull.Sext6.Gen6.TopData.N7g4p2
import LRSpectrumFull.Sext6.Gen6.TopData.N7g4p3
import LRSpectrumFull.Sext6.Gen6.TopData.N7g4p4
import LRSpectrumFull.Sext6.Gen6.TopData.N7g5p0
import LRSpectrumFull.Sext6.Gen6.TopData.N7g5p1
import LRSpectrumFull.Sext6.Gen6.TopData.N7g5p2
import LRSpectrumFull.Sext6.Gen6.TopData.N7g5p3
import LRSpectrumFull.Sext6.Gen6.TopData.N7g5p4
import LRSpectrumFull.Sext6.Gen6.TopData.N7g5p5
import LRSpectrumFull.Sext6.Gen6.TopData.N7g5p6
import LRSpectrumFull.Sext6.Gen6.TopData.N7g5p7
import LRSpectrumFull.Sext6.Gen6.TopData.N7g5p8
import LRSpectrumFull.Sext6.Gen6.TopData.N7g6p0
import LRSpectrumFull.Sext6.Gen6.TopData.N7g6p1
import LRSpectrumFull.Sext6.Gen6.TopData.N7g6p2
import LRSpectrumFull.Sext6.Gen6.TopData.N7g6p3
import LRSpectrumFull.Sext6.Gen6.TopData.N7g6p4
import LRSpectrumFull.Sext6.Gen6.TopData.N7g6p5
import LRSpectrumFull.Sext6.Gen6.TopData.N7g7p0
import LRSpectrumFull.Sext6.Gen6.TopData.N7g7p1
import LRSpectrumFull.Sext6.Gen6.TopData.N7g7p2
import LRSpectrumFull.Sext6.Gen6.TopData.N7g8p0

namespace Gen6.Top

set_option Elab.async false

noncomputable def node7g4 : List TChild := node7g4p0 ++ node7g4p1 ++ node7g4p2 ++ node7g4p3 ++ node7g4p4

theorem node7g4_ok : node7g4.all (childOK1 repH [2, 1, 1, 1, 0, 0] [[0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 1], [0, -1, 1, 0, 0, 0], [0, -1, 0, 1, 0, 0], [1, 0, -1, -1, 0, 0]]) = true := by
  simp only [node7g4, List.all_append, Bool.and_true, node7g4p0_ok, node7g4p1_ok, node7g4p2_ok, node7g4p3_ok, node7g4p4_ok]

noncomputable def node7g5 : List TChild := node7g5p0 ++ node7g5p1 ++ node7g5p2 ++ node7g5p3 ++ node7g5p4 ++ node7g5p5 ++ node7g5p6 ++ node7g5p7 ++ node7g5p8

theorem node7g5_ok : node7g5.all (childOK1 repH [2, 1, 1, 1, 0, 0] [[0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 1], [0, -1, 1, 0, 0, 0], [0, -1, 0, 1, 0, 0], [1, 0, -1, -1, 0, 0]]) = true := by
  simp only [node7g5, List.all_append, Bool.and_true, node7g5p0_ok, node7g5p1_ok, node7g5p2_ok, node7g5p3_ok, node7g5p4_ok, node7g5p5_ok, node7g5p6_ok, node7g5p7_ok, node7g5p8_ok]

noncomputable def node7g6 : List TChild := node7g6p0 ++ node7g6p1 ++ node7g6p2 ++ node7g6p3 ++ node7g6p4 ++ node7g6p5

theorem node7g6_ok : node7g6.all (childOK1 repH [2, 1, 1, 1, 0, 0] [[0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 1], [0, -1, 1, 0, 0, 0], [0, -1, 0, 1, 0, 0], [1, 0, -1, -1, 0, 0]]) = true := by
  simp only [node7g6, List.all_append, Bool.and_true, node7g6p0_ok, node7g6p1_ok, node7g6p2_ok, node7g6p3_ok, node7g6p4_ok, node7g6p5_ok]

noncomputable def node7g7 : List TChild := node7g7p0 ++ node7g7p1 ++ node7g7p2

theorem node7g7_ok : node7g7.all (childOK1 repH [2, 1, 1, 1, 0, 0] [[0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 1], [0, -1, 1, 0, 0, 0], [0, -1, 0, 1, 0, 0], [1, 0, -1, -1, 0, 0]]) = true := by
  simp only [node7g7, List.all_append, Bool.and_true, node7g7p0_ok, node7g7p1_ok, node7g7p2_ok]

noncomputable def node7g8 : List TChild := node7g8p0

theorem node7g8_ok : node7g8.all (childOK1 repH [2, 1, 1, 1, 0, 0] [[0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 1], [0, -1, 1, 0, 0, 0], [0, -1, 0, 1, 0, 0], [1, 0, -1, -1, 0, 0]]) = true := by
  simp only [node7g8, List.all_append, Bool.and_true, node7g8p0_ok]

noncomputable def node7 : TNode where
  h1 := [2, 1, 1, 1, 0, 0]
  b := [[0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 1], [0, -1, 1, 0, 0, 0], [0, -1, 0, 1, 0, 0], [1, 0, -1, -1, 0, 0]]
  e := [0, 0, 0, 1, 0, 0]
  X := [[0, 0, 1, 1, 1], [0, 0, 0, 0, 0], [0, 0, 1, 0, 0], [0, 0, 0, 1, 0], [1, 0, 0, 0, 0], [0, 1, 0, 0, 0]]
  D := 7
  adj := [[7, 0, 0, 0, 0], [0, 7, 0, 0, 0], [0, 0, 5, -2, 1], [0, 0, -2, 5, 1], [0, 0, 1, 1, 3]]
  wn := [3, 6, 6, 6, 7, 7]
  balls := [{ t := [576000510494, 522263282577, 862585901554, 862585946125, 388735945114], r := 306525131 }, { t := [587521519212, 601027397318, 236923973659, 236925903398, 710775787466], r := 306525047 }, { t := [434467117221, 435701706414, 340509791292, 72662805122, 753681623907], r := 242521357 }, { t := [413484986530, 413483685443, 1032985876706, 730380489719, 333974718408], r := 224835690 }, { t := [780781941711, 446950847889, 580623539421, 1053466581837, 271943819301], r := 132302235 }, { t := [251055196014, 514821652356, 662138882149, 662138421642, 886904435265], r := 43788895 }, { t := [228247100647, 416154876911, 662138572920, 662139835038, 886905069769], r := 43788559 }, { t := [828001985282, 235165505519, 437371252075, 437375674617, 212606190855], r := 43787996 }, { t := [300921212271, 225925204934, 442908980138, 433881093397, 211160601272], r := 41631748 }]
  box := [4, 4, 6, 6, 7]
  fast := ⟨[(7, 0, 0, 0), (0, 0, 0, 1), (0, 0, 0, 2), (0, 0, 0, 3), (0, 0, 0, 4), (7, 0, 1, 1), (0, 0, 1, 2), (0, 0, 1, 3), (0, 0, 1, 4), (5, 0, 2, 2), (0, 4, 2, 3), (2, 0, 2, 4), (5, 0, 3, 3), (2, 0, 3, 4), (3, 0, 4, 4)], [(0, 0), (0, 0), (0, 3), (4, 0), (0, 2)], 7, 1, 30442280522799760164, 4236986529430162636800, 147, 49, 298606669693173366784, 189, [([(576000510494, 0), (522263282577, 0), (862585901554, 0), (862585946125, 0), (388735945114, 0)], 2536856710233313347), ([(587521519212, 0), (601027397318, 0), (236923973659, 0), (236925903398, 0), (710775787466, 0)], 2536855319835509643), ([(434467117221, 0), (435701706414, 0), (340509791292, 0), (72662805122, 0), (753681623907, 0)], 1588048432230279123), ([(413484986530, 0), (413483685443, 0), (1032985876706, 0), (730380489719, 0), (333974718408, 0)], 1364879362439954700), ([(780781941711, 0), (446950847889, 0), (580623539421, 0), (1053466581837, 0), (271943819301, 0)], 472604797421871075), ([(251055196014, 0), (514821652356, 0), (662138882149, 0), (662138421642, 0), (886904435265, 0)], 51771617783667675), ([(228247100647, 0), (416154876911, 0), (662138572920, 0), (662139835038, 0), (886905069769, 0)], 51770823281004987), ([(828001985282, 0), (235165505519, 0), (437371252075, 0), (437375674617, 0), (212606190855, 0)], 51769492029792432), ([(300921212271, 0), (225925204934, 0), (442908980138, 0), (433881093397, 0), (211160601272, 0)], 46796465921458608)], [], [[], [], [], [], []]⟩
  groups := [([] : List TChild), ([] : List TChild), ([] : List TChild), ([] : List TChild), node7g4, node7g5, node7g6, node7g7, node7g8]

theorem node7_core : (rootS node7.h1 && nodeCore node7) = true := by decide +kernel

end Gen6.Top
