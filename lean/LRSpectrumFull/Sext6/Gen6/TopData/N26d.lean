import LRSpectrumFull.Sext6.Gen6.TopData.RepH
import LRSpectrumFull.Sext6.Gen6.TopData.N26g3p0
import LRSpectrumFull.Sext6.Gen6.TopData.N26g4p0
import LRSpectrumFull.Sext6.Gen6.TopData.N26g5p0
import LRSpectrumFull.Sext6.Gen6.TopData.N26g6p0

namespace Gen6.Top

set_option Elab.async false

noncomputable def node26g3 : List TChild := node26g3p0

theorem node26g3_ok : node26g3.all (childOK1 repH [3, 2, 1, 0, 0, 0] [[0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 1], [1, -1, -1, 0, 0, 0], [0, 1, -2, 0, 0, 0]]) = true := by
  simp only [node26g3, List.all_append, Bool.and_true, node26g3p0_ok]

noncomputable def node26g4 : List TChild := node26g4p0

theorem node26g4_ok : node26g4.all (childOK1 repH [3, 2, 1, 0, 0, 0] [[0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 1], [1, -1, -1, 0, 0, 0], [0, 1, -2, 0, 0, 0]]) = true := by
  simp only [node26g4, List.all_append, Bool.and_true, node26g4p0_ok]

noncomputable def node26g5 : List TChild := node26g5p0

theorem node26g5_ok : node26g5.all (childOK1 repH [3, 2, 1, 0, 0, 0] [[0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 1], [1, -1, -1, 0, 0, 0], [0, 1, -2, 0, 0, 0]]) = true := by
  simp only [node26g5, List.all_append, Bool.and_true, node26g5p0_ok]

noncomputable def node26g6 : List TChild := node26g6p0

theorem node26g6_ok : node26g6.all (childOK1 repH [3, 2, 1, 0, 0, 0] [[0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 1], [1, -1, -1, 0, 0, 0], [0, 1, -2, 0, 0, 0]]) = true := by
  simp only [node26g6, List.all_append, Bool.and_true, node26g6p0_ok]

noncomputable def node26 : TNode where
  h1 := [3, 2, 1, 0, 0, 0]
  b := [[0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 1], [1, -1, -1, 0, 0, 0], [0, 1, -2, 0, 0, 0]]
  e := [0, 0, 1, 0, 0, 0]
  X := [[0, 0, 0, 1, 1], [0, 0, 0, 0, 1], [0, 0, 0, 0, 0], [1, 0, 0, 0, 0], [0, 1, 0, 0, 0], [0, 0, 1, 0, 0]]
  D := 14
  adj := [[14, 0, 0, 0, 0], [0, 14, 0, 0, 0], [0, 0, 14, 0, 0], [0, 0, 0, 5, -1], [0, 0, 0, -1, 3]]
  wn := [5, 10, 13, 14, 14, 14]
  balls := [{ t := [549755650219, 549755743649, 549755723426, 579919163740, 1079501122985], r := 357913781 }, { t := [385667394147, 402293255935, 385666455641, 304217041515, 658539660159], r := 197669270 }, { t := [703915237706, 364335320555, 364333912310, 808042503756, 471745984594], r := 176837865 }, { t := [336840600970, 762671038956, 762671261395, 824472748712, 303147421370], r := 149988699 }]
  box := [3, 3, 3, 6, 8]
  fast := ⟨[(14, 0, 0, 0), (0, 0, 0, 1), (0, 0, 0, 2), (0, 0, 0, 3), (0, 0, 0, 4), (14, 0, 1, 1), (0, 0, 1, 2), (0, 0, 1, 3), (0, 0, 1, 4), (14, 0, 2, 2), (0, 0, 2, 3), (0, 0, 2, 4), (5, 0, 3, 3), (0, 2, 3, 4), (3, 0, 4, 4)], [(0, 0), (0, 0), (0, 0), (0, 3), (0, 5)], 14, 1, 41505136980027971364, 8473973058860325273600, 588, 196, 597213339386346733568, 378, [([(549755650219, 0), (549755743649, 0), (549755723426, 0), (579919163740, 0), (1079501122985, 0)], 3458761415002330947), ([(385667394147, 0), (402293255935, 0), (385666455641, 0), (304217041515, 0), (658539660159, 0)], 1054974788162988300), ([(703915237706, 0), (364335320555, 0), (364333912310, 0), (808042503756, 0), (471745984594, 0)], 844334023439472075), ([(336840600970, 0), (762671038956, 0), (762671261395, 0), (824472748712, 0), (303147421370, 0)], 607408465348240227)], [], [[], [], [], [], []]⟩
  groups := [([] : List TChild), ([] : List TChild), ([] : List TChild), node26g3, node26g4, node26g5, node26g6]

theorem node26_core : (rootS node26.h1 && nodeCore node26) = true := by decide +kernel

end Gen6.Top
