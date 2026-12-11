import LRSpectrumFull.Sext6.Gen6.TopData.RepH
import LRSpectrumFull.Sext6.Gen6.TopData.N8g5p0
import LRSpectrumFull.Sext6.Gen6.TopData.N8g5p1
import LRSpectrumFull.Sext6.Gen6.TopData.N8g6p0
import LRSpectrumFull.Sext6.Gen6.TopData.N8g6p1
import LRSpectrumFull.Sext6.Gen6.TopData.N8g6p2
import LRSpectrumFull.Sext6.Gen6.TopData.N8g7p0
import LRSpectrumFull.Sext6.Gen6.TopData.N8g7p1
import LRSpectrumFull.Sext6.Gen6.TopData.N8g7p2
import LRSpectrumFull.Sext6.Gen6.TopData.N8g8p0
import LRSpectrumFull.Sext6.Gen6.TopData.N8g8p1
import LRSpectrumFull.Sext6.Gen6.TopData.N8g9p0
import LRSpectrumFull.Sext6.Gen6.TopData.N8g10p0

namespace Gen6.Top

set_option Elab.async false

noncomputable def node8g5 : List TChild := node8g5p0 ++ node8g5p1

theorem node8g5_ok : node8g5.all (childOK1 repH [2, 1, 1, 1, 1, 0] [[0, -1, 1, 0, 0, 0], [0, -1, 0, 1, 0, 0], [0, -1, 0, 0, 1, 0], [0, 0, 0, 0, 0, 1], [1, 0, -1, -1, 0, 0]]) = true := by
  simp only [node8g5, List.all_append, Bool.and_true, node8g5p0_ok, node8g5p1_ok]

noncomputable def node8g6 : List TChild := node8g6p0 ++ node8g6p1 ++ node8g6p2

theorem node8g6_ok : node8g6.all (childOK1 repH [2, 1, 1, 1, 1, 0] [[0, -1, 1, 0, 0, 0], [0, -1, 0, 1, 0, 0], [0, -1, 0, 0, 1, 0], [0, 0, 0, 0, 0, 1], [1, 0, -1, -1, 0, 0]]) = true := by
  simp only [node8g6, List.all_append, Bool.and_true, node8g6p0_ok, node8g6p1_ok, node8g6p2_ok]

noncomputable def node8g7 : List TChild := node8g7p0 ++ node8g7p1 ++ node8g7p2

theorem node8g7_ok : node8g7.all (childOK1 repH [2, 1, 1, 1, 1, 0] [[0, -1, 1, 0, 0, 0], [0, -1, 0, 1, 0, 0], [0, -1, 0, 0, 1, 0], [0, 0, 0, 0, 0, 1], [1, 0, -1, -1, 0, 0]]) = true := by
  simp only [node8g7, List.all_append, Bool.and_true, node8g7p0_ok, node8g7p1_ok, node8g7p2_ok]

noncomputable def node8g8 : List TChild := node8g8p0 ++ node8g8p1

theorem node8g8_ok : node8g8.all (childOK1 repH [2, 1, 1, 1, 1, 0] [[0, -1, 1, 0, 0, 0], [0, -1, 0, 1, 0, 0], [0, -1, 0, 0, 1, 0], [0, 0, 0, 0, 0, 1], [1, 0, -1, -1, 0, 0]]) = true := by
  simp only [node8g8, List.all_append, Bool.and_true, node8g8p0_ok, node8g8p1_ok]

noncomputable def node8g9 : List TChild := node8g9p0

theorem node8g9_ok : node8g9.all (childOK1 repH [2, 1, 1, 1, 1, 0] [[0, -1, 1, 0, 0, 0], [0, -1, 0, 1, 0, 0], [0, -1, 0, 0, 1, 0], [0, 0, 0, 0, 0, 1], [1, 0, -1, -1, 0, 0]]) = true := by
  simp only [node8g9, List.all_append, Bool.and_true, node8g9p0_ok]

noncomputable def node8g10 : List TChild := node8g10p0

theorem node8g10_ok : node8g10.all (childOK1 repH [2, 1, 1, 1, 1, 0] [[0, -1, 1, 0, 0, 0], [0, -1, 0, 1, 0, 0], [0, -1, 0, 0, 1, 0], [0, 0, 0, 0, 0, 1], [1, 0, -1, -1, 0, 0]]) = true := by
  simp only [node8g10, List.all_append, Bool.and_true, node8g10p0_ok]

noncomputable def node8 : TNode where
  h1 := [2, 1, 1, 1, 1, 0]
  b := [[0, -1, 1, 0, 0, 0], [0, -1, 0, 1, 0, 0], [0, -1, 0, 0, 1, 0], [0, 0, 0, 0, 0, 1], [1, 0, -1, -1, 0, 0]]
  e := [0, 0, 0, 0, 1, 0]
  X := [[1, 1, 0, 0, 1], [0, 0, 0, 0, 0], [1, 0, 0, 0, 0], [0, 1, 0, 0, 0], [0, 0, 1, 0, 0], [0, 0, 0, 1, 0]]
  D := 8
  adj := [[7, -1, -3, 0, 2], [-1, 7, -3, 0, 2], [-3, -3, 7, 0, -2], [0, 0, 0, 8, 0], [2, 2, -2, 0, 4]]
  wn := [4, 7, 7, 7, 7, 8]
  balls := [{ t := [1052617998163, 1099311663593, 573272977644, 549755816262, 526422488656], r := 357913939 }, { t := [382733572436, 382732342641, 716778964824, 702005423627, 765466504698], r := 208255632 }, { t := [716763175239, 716807328071, 382728656289, 624301821706, 334039132022], r := 208246728 }, { t := [27496440230, 321433306687, 375290895233, 435811774569, 751714705725], r := 200486602 }, { t := [858974949040, 650300344229, 344874402578, 374261101196, 305427218692], r := 168730778 }, { t := [607719270950, 607718125036, 662962941783, 579077552333, 287095314968], r := 143413710 }, { t := [32066603752, 430652951886, 318395922288, 771784407361, 809557342055], r := 141088863 }, { t := [1042836030624, 564343750375, 295921527620, 472911955352, 268421981761], r := 117625616 }, { t := [1097941335962, 590913629121, 804839900620, 422795883479, 293101720990], r := 116320937 }, { t := [547943296910, 547942544402, 292271486378, 798156295995, 836589242999], r := 110029951 }]
  box := [5, 5, 5, 3, 6]
  fast := ⟨[(7, 0, 0, 0), (0, 2, 0, 1), (0, 6, 0, 2), (0, 0, 0, 3), (4, 0, 0, 4), (7, 0, 1, 1), (0, 6, 1, 2), (0, 0, 1, 3), (4, 0, 1, 4), (7, 0, 2, 2), (0, 0, 2, 3), (0, 4, 2, 4), (8, 0, 3, 3), (0, 0, 3, 4), (4, 0, 4, 4)], [(0, 3), (0, 3), (7, 0), (0, 0), (0, 2)], 8, 1, 41505173624680613604, 4842270319348757299200, 192, 64, 341264765363626704896, 216, [([(1052617998163, 0), (1099311663593, 0), (573272977644, 0), (549755816262, 0), (526422488656, 0)], 3458764468723384467), ([(382733572436, 0), (382732342641, 0), (716778964824, 0), (702005423627, 0), (765466504698, 0)], 1171001023012424448), ([(716763175239, 0), (716807328071, 0), (382728656289, 0), (624301821706, 0), (334039132022, 0)], 1170900892513061568), ([(27496440230, 0), (321433306687, 0), (375290895233, 0), (435811774569, 0), (751714705725, 0)], 1085261694700672908), ([(858974949040, 0), (650300344229, 0), (344874402578, 0), (374261101196, 0), (305427218692, 0)], 768692037001102668), ([(607719270950, 0), (607718125036, 0), (662962941783, 0), (579077552333, 0), (287095314968, 0)], 555322289831030700), ([(32066603752, 0), (430652951886, 0), (318395922288, 0), (771784407361, 0), (809557342055, 0)], 537463816091084763), ([(1042836030624, 0), (564343750375, 0), (295921527620, 0), (472911955352, 0), (268421981761, 0)], 373566209563245312), ([(1097941335962, 0), (590913629121, 0), (804839900620, 0), (422795883479, 0), (293101720990, 0)], 365325130383065163), ([(547943296910, 0), (547942544402, 0), (292271486378, 0), (798156295995, 0), (836589242999, 0)], 326877933160684827)], [], [[], [], [], [], []]⟩
  groups := [([] : List TChild), ([] : List TChild), ([] : List TChild), ([] : List TChild), ([] : List TChild), node8g5, node8g6, node8g7, node8g8, node8g9, node8g10]

theorem node8_core : (rootS node8.h1 && nodeCore node8) = true := by decide +kernel

end Gen6.Top
