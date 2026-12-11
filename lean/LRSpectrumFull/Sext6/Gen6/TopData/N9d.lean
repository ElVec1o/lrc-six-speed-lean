import LRSpectrumFull.Sext6.Gen6.TopData.RepH
import LRSpectrumFull.Sext6.Gen6.TopData.N9g6p0
import LRSpectrumFull.Sext6.Gen6.TopData.N9g6p1
import LRSpectrumFull.Sext6.Gen6.TopData.N9g6p2
import LRSpectrumFull.Sext6.Gen6.TopData.N9g7p0
import LRSpectrumFull.Sext6.Gen6.TopData.N9g7p1
import LRSpectrumFull.Sext6.Gen6.TopData.N9g7p2
import LRSpectrumFull.Sext6.Gen6.TopData.N9g7p3
import LRSpectrumFull.Sext6.Gen6.TopData.N9g7p4
import LRSpectrumFull.Sext6.Gen6.TopData.N9g7p5
import LRSpectrumFull.Sext6.Gen6.TopData.N9g8p0
import LRSpectrumFull.Sext6.Gen6.TopData.N9g8p1
import LRSpectrumFull.Sext6.Gen6.TopData.N9g8p2
import LRSpectrumFull.Sext6.Gen6.TopData.N9g8p3
import LRSpectrumFull.Sext6.Gen6.TopData.N9g8p4
import LRSpectrumFull.Sext6.Gen6.TopData.N9g9p0
import LRSpectrumFull.Sext6.Gen6.TopData.N9g9p1
import LRSpectrumFull.Sext6.Gen6.TopData.N9g9p2
import LRSpectrumFull.Sext6.Gen6.TopData.N9g9p3
import LRSpectrumFull.Sext6.Gen6.TopData.N9g10p0
import LRSpectrumFull.Sext6.Gen6.TopData.N9g10p1
import LRSpectrumFull.Sext6.Gen6.TopData.N9g11p0

namespace Gen6.Top

set_option Elab.async false

noncomputable def node9g6 : List TChild := node9g6p0 ++ node9g6p1 ++ node9g6p2

theorem node9g6_ok : node9g6.all (childOK1 repH [2, 1, 1, 1, 1, 1] [[0, -1, 1, 0, 0, 0], [0, -1, 0, 1, 0, 0], [0, -1, 0, 0, 1, 0], [0, -1, 0, 0, 0, 1], [1, 0, -1, -1, 0, 0]]) = true := by
  simp only [node9g6, List.all_append, Bool.and_true, node9g6p0_ok, node9g6p1_ok, node9g6p2_ok]

noncomputable def node9g7 : List TChild := node9g7p0 ++ node9g7p1 ++ node9g7p2 ++ node9g7p3 ++ node9g7p4 ++ node9g7p5

theorem node9g7_ok : node9g7.all (childOK1 repH [2, 1, 1, 1, 1, 1] [[0, -1, 1, 0, 0, 0], [0, -1, 0, 1, 0, 0], [0, -1, 0, 0, 1, 0], [0, -1, 0, 0, 0, 1], [1, 0, -1, -1, 0, 0]]) = true := by
  simp only [node9g7, List.all_append, Bool.and_true, node9g7p0_ok, node9g7p1_ok, node9g7p2_ok, node9g7p3_ok, node9g7p4_ok, node9g7p5_ok]

noncomputable def node9g8 : List TChild := node9g8p0 ++ node9g8p1 ++ node9g8p2 ++ node9g8p3 ++ node9g8p4

theorem node9g8_ok : node9g8.all (childOK1 repH [2, 1, 1, 1, 1, 1] [[0, -1, 1, 0, 0, 0], [0, -1, 0, 1, 0, 0], [0, -1, 0, 0, 1, 0], [0, -1, 0, 0, 0, 1], [1, 0, -1, -1, 0, 0]]) = true := by
  simp only [node9g8, List.all_append, Bool.and_true, node9g8p0_ok, node9g8p1_ok, node9g8p2_ok, node9g8p3_ok, node9g8p4_ok]

noncomputable def node9g9 : List TChild := node9g9p0 ++ node9g9p1 ++ node9g9p2 ++ node9g9p3

theorem node9g9_ok : node9g9.all (childOK1 repH [2, 1, 1, 1, 1, 1] [[0, -1, 1, 0, 0, 0], [0, -1, 0, 1, 0, 0], [0, -1, 0, 0, 1, 0], [0, -1, 0, 0, 0, 1], [1, 0, -1, -1, 0, 0]]) = true := by
  simp only [node9g9, List.all_append, Bool.and_true, node9g9p0_ok, node9g9p1_ok, node9g9p2_ok, node9g9p3_ok]

noncomputable def node9g10 : List TChild := node9g10p0 ++ node9g10p1

theorem node9g10_ok : node9g10.all (childOK1 repH [2, 1, 1, 1, 1, 1] [[0, -1, 1, 0, 0, 0], [0, -1, 0, 1, 0, 0], [0, -1, 0, 0, 1, 0], [0, -1, 0, 0, 0, 1], [1, 0, -1, -1, 0, 0]]) = true := by
  simp only [node9g10, List.all_append, Bool.and_true, node9g10p0_ok, node9g10p1_ok]

noncomputable def node9g11 : List TChild := node9g11p0

theorem node9g11_ok : node9g11.all (childOK1 repH [2, 1, 1, 1, 1, 1] [[0, -1, 1, 0, 0, 0], [0, -1, 0, 1, 0, 0], [0, -1, 0, 0, 1, 0], [0, -1, 0, 0, 0, 1], [1, 0, -1, -1, 0, 0]]) = true := by
  simp only [node9g11, List.all_append, Bool.and_true, node9g11p0_ok]

noncomputable def node9 : TNode where
  h1 := [2, 1, 1, 1, 1, 1]
  b := [[0, -1, 1, 0, 0, 0], [0, -1, 0, 1, 0, 0], [0, -1, 0, 0, 1, 0], [0, -1, 0, 0, 0, 1], [1, 0, -1, -1, 0, 0]]
  e := [0, 0, 0, 0, 0, 1]
  X := [[1, 1, 0, 0, 1], [0, 0, 0, 0, 0], [1, 0, 0, 0, 0], [0, 1, 0, 0, 0], [0, 0, 1, 0, 0], [0, 0, 0, 1, 0]]
  D := 9
  adj := [[9, 0, -3, -3, 3], [0, 9, -3, -3, 3], [-3, -3, 8, -1, -2], [-3, -3, -1, 8, -2], [3, 3, -2, -2, 5]]
  wn := [5, 8, 8, 8, 8, 8]
  balls := [{ t := [185835983415, 186589709066, 611094549019, 604407705903, 675005725997], r := 316089242 }, { t := [882702652586, 882701041429, 516090104207, 545503098482, 411162306513], r := 298606962 }, { t := [1050045206430, 755899713942, 691146811620, 400721499828, 355177232676], r := 225255178 }, { t := [159622884879, 915083216507, 374772382264, 374772381733, 537111229114], r := 198377057 }, { t := [926396546145, 178571084094, 731189483670, 731189719281, 546892833734], r := 191695486 }, { t := [1094857699067, 89495789757, 338223996662, 338223047872, 756634238544], r := 160518885 }, { t := [489395910034, 468525560994, 780205326660, 780200993351, 808700796055], r := 140923241 }, { t := [558736647427, 558726048450, 818877021570, 543267041383, 839315786091], r := 100811601 }, { t := [157493286141, 621500154629, 811572643416, 853985928516, 867026551729], r := 64503221 }, { t := [651759673803, 651759539892, 618082754135, 506049522931, 880387132515], r := 47000007 }]
  box := [6, 6, 6, 6, 7]
  fast := ⟨[(9, 0, 0, 0), (0, 0, 0, 1), (0, 6, 0, 2), (0, 6, 0, 3), (6, 0, 0, 4), (9, 0, 1, 1), (0, 6, 1, 2), (0, 6, 1, 3), (6, 0, 1, 4), (8, 0, 2, 2), (0, 2, 2, 3), (0, 4, 2, 4), (8, 0, 3, 3), (0, 4, 3, 4), (5, 0, 4, 4)], [(0, 3), (0, 3), (0, 1), (8, 0), (0, 2)], 9, 1, 32371620486235598736, 5447554109267351961600, 243, 81, 383922861034080043008, 243, [([(185835983415, 0), (186589709066, 0), (611094549019, 0), (604407705903, 0), (675005725997, 0)], 2697635040519633228), ([(882702652586, 0), (882701041429, 0), (516090104207, 0), (545503098482, 0), (411162306513, 0)], 2407485179381474988), ([(1050045206430, 0), (755899713942, 0), (691146811620, 0), (400721499828, 0), (355177232676, 0)], 1369977170826915468), ([(159622884879, 0), (915083216507, 0), (374772382264, 0), (374772381733, 0), (537111229114, 0)], 1062543332087493723), ([(926396546145, 0), (178571084094, 0), (731189483670, 0), (731189719281, 0), (546892833734, 0)], 992173302524957292), ([(1094857699067, 0), (89495789757, 0), (338223996662, 0), (338223047872, 0), (756634238544, 0)], 695690435924367075), ([(489395910034, 0), (468525560994, 0), (780205326660, 0), (780200993351, 0), (808700796055, 0)], 536202716056490187), ([(558736647427, 0), (558726048450, 0), (818877021570, 0), (543267041383, 0), (839315786091, 0)], 274400430196946427), ([(157493286141, 0), (621500154629, 0), (811572643416, 0), (853985928516, 0), (867026551729, 0)], 112337969023120707), ([(651759673803, 0), (651759539892, 0), (618082754135, 0), (506049522931, 0), (880387132515, 0)], 59643017766001323)], [], [[], [], [], [], []]⟩
  groups := [([] : List TChild), ([] : List TChild), ([] : List TChild), ([] : List TChild), ([] : List TChild), ([] : List TChild), node9g6, node9g7, node9g8, node9g9, node9g10, node9g11, ([] : List TChild)]

theorem node9_core : (rootS node9.h1 && nodeCore node9) = true := by decide +kernel

end Gen6.Top
