import LRSpectrumFull.Sext6.Gen6.TopData.RepH
import LRSpectrumFull.Sext6.Gen6.TopData.N12g4p0
import LRSpectrumFull.Sext6.Gen6.TopData.N12g4p1
import LRSpectrumFull.Sext6.Gen6.TopData.N12g4p2
import LRSpectrumFull.Sext6.Gen6.TopData.N12g5p0
import LRSpectrumFull.Sext6.Gen6.TopData.N12g5p1
import LRSpectrumFull.Sext6.Gen6.TopData.N12g5p2
import LRSpectrumFull.Sext6.Gen6.TopData.N12g5p3
import LRSpectrumFull.Sext6.Gen6.TopData.N12g5p4
import LRSpectrumFull.Sext6.Gen6.TopData.N12g5p5
import LRSpectrumFull.Sext6.Gen6.TopData.N12g5p6
import LRSpectrumFull.Sext6.Gen6.TopData.N12g6p0
import LRSpectrumFull.Sext6.Gen6.TopData.N12g6p1
import LRSpectrumFull.Sext6.Gen6.TopData.N12g6p2
import LRSpectrumFull.Sext6.Gen6.TopData.N12g6p3
import LRSpectrumFull.Sext6.Gen6.TopData.N12g6p4
import LRSpectrumFull.Sext6.Gen6.TopData.N12g7p0
import LRSpectrumFull.Sext6.Gen6.TopData.N12g7p1
import LRSpectrumFull.Sext6.Gen6.TopData.N12g8p0

namespace Gen6.Top

set_option Elab.async false

noncomputable def node12g4 : List TChild := node12g4p0 ++ node12g4p1 ++ node12g4p2

theorem node12g4_ok : node12g4.all (childOK1 repH [2, 2, 1, 1, 1, 0] [[0, 0, 0, 0, 0, 1], [1, -1, 0, 0, 0, 0], [0, 0, -1, 1, 0, 0], [0, 0, -1, 0, 1, 0], [0, 1, 0, -1, -1, 0]]) = true := by
  simp only [node12g4, List.all_append, Bool.and_true, node12g4p0_ok, node12g4p1_ok, node12g4p2_ok]

noncomputable def node12g5 : List TChild := node12g5p0 ++ node12g5p1 ++ node12g5p2 ++ node12g5p3 ++ node12g5p4 ++ node12g5p5 ++ node12g5p6

theorem node12g5_ok : node12g5.all (childOK1 repH [2, 2, 1, 1, 1, 0] [[0, 0, 0, 0, 0, 1], [1, -1, 0, 0, 0, 0], [0, 0, -1, 1, 0, 0], [0, 0, -1, 0, 1, 0], [0, 1, 0, -1, -1, 0]]) = true := by
  simp only [node12g5, List.all_append, Bool.and_true, node12g5p0_ok, node12g5p1_ok, node12g5p2_ok, node12g5p3_ok, node12g5p4_ok, node12g5p5_ok, node12g5p6_ok]

noncomputable def node12g6 : List TChild := node12g6p0 ++ node12g6p1 ++ node12g6p2 ++ node12g6p3 ++ node12g6p4

theorem node12g6_ok : node12g6.all (childOK1 repH [2, 2, 1, 1, 1, 0] [[0, 0, 0, 0, 0, 1], [1, -1, 0, 0, 0, 0], [0, 0, -1, 1, 0, 0], [0, 0, -1, 0, 1, 0], [0, 1, 0, -1, -1, 0]]) = true := by
  simp only [node12g6, List.all_append, Bool.and_true, node12g6p0_ok, node12g6p1_ok, node12g6p2_ok, node12g6p3_ok, node12g6p4_ok]

noncomputable def node12g7 : List TChild := node12g7p0 ++ node12g7p1

theorem node12g7_ok : node12g7.all (childOK1 repH [2, 2, 1, 1, 1, 0] [[0, 0, 0, 0, 0, 1], [1, -1, 0, 0, 0, 0], [0, 0, -1, 1, 0, 0], [0, 0, -1, 0, 1, 0], [0, 1, 0, -1, -1, 0]]) = true := by
  simp only [node12g7, List.all_append, Bool.and_true, node12g7p0_ok, node12g7p1_ok]

noncomputable def node12g8 : List TChild := node12g8p0

theorem node12g8_ok : node12g8.all (childOK1 repH [2, 2, 1, 1, 1, 0] [[0, 0, 0, 0, 0, 1], [1, -1, 0, 0, 0, 0], [0, 0, -1, 1, 0, 0], [0, 0, -1, 0, 1, 0], [0, 1, 0, -1, -1, 0]]) = true := by
  simp only [node12g8, List.all_append, Bool.and_true, node12g8p0_ok]

noncomputable def node12 : TNode where
  h1 := [2, 2, 1, 1, 1, 0]
  b := [[0, 0, 0, 0, 0, 1], [1, -1, 0, 0, 0, 0], [0, 0, -1, 1, 0, 0], [0, 0, -1, 0, 1, 0], [0, 1, 0, -1, -1, 0]]
  e := [0, 0, 0, 0, 1, 0]
  X := [[0, 1, 1, 1, 1], [0, 0, 1, 1, 1], [0, 0, 0, 0, 0], [0, 0, 1, 0, 0], [0, 0, 0, 1, 0], [1, 0, 0, 0, 0]]
  D := 11
  adj := [[11, 0, 0, 0, 0], [0, 7, 1, 1, 3], [0, 1, 8, -3, 2], [0, 1, -3, 8, 2], [0, 3, 2, 2, 6]]
  wn := [7, 7, 10, 10, 10, 11]
  balls := [{ t := [541202652873, 448975625831, 299290893340, 299316903659, 897950649059], r := 325294448 }, { t := [583235348892, 650598708045, 800418252442, 799871766822, 201685321293], r := 325218422 }, { t := [388899524184, 366540755010, 739419427513, 739421525909, 19238693924], r := 200827288 }, { t := [711391635862, 577435778104, 200570754462, 521781251707, 922922585665], r := 198605560 }, { t := [573244323118, 304034751239, 935683896121, 935722212225, 608069116450], r := 147860141 }, { t := [385314914572, 795558578992, 164088784102, 164066640669, 491605717811], r := 147760160 }, { t := [385675304078, 293783053715, 902928070122, 980732181352, 587565728358], r := 135310167 }, { t := [310770274514, 835042220115, 290247213323, 1089590246061, 570572644393], r := 99425279 }, { t := [432829445637, 263903930843, 807456227510, 807462966391, 527807574818], r := 98732155 }, { t := [839052597935, 854669434475, 281447454337, 127852284545, 609827572344], r := 75397515 }]
  box := [4, 5, 5, 5, 7]
  fast := ⟨[(11, 0, 0, 0), (0, 0, 0, 1), (0, 0, 0, 2), (0, 0, 0, 3), (0, 0, 0, 4), (7, 0, 1, 1), (2, 0, 1, 2), (2, 0, 1, 3), (6, 0, 1, 4), (8, 0, 2, 2), (0, 6, 2, 3), (4, 0, 2, 4), (8, 0, 3, 3), (4, 0, 3, 4), (6, 0, 4, 4)], [(0, 0), (0, 2), (0, 5), (6, 0), (0, 4)], 11, 1, 34284538839478404096, 6658121689104541286400, 363, 121, 469239052374986719232, 297, [([(541202652873, 0), (448975625831, 0), (299290893340, 0), (299316903659, 0), (897950649059, 0)], 2857044903289867008), ([(583235348892, 0), (650598708045, 0), (800418252442, 0), (799871766822, 0), (201685321293, 0)], 2855709594220592268), ([(388899524184, 0), (366540755010, 0), (739419427513, 0), (739421525909, 0), (19238693924, 0)], 1088953189346743488), ([(711391635862, 0), (577435778104, 0), (200570754462, 0), (521781251707, 0), (922922585665, 0)], 1064992548498667200), ([(573244323118, 0), (304034751239, 0), (935683896121, 0), (935722212225, 0), (608069116450, 0)], 590290775006576787), ([(385314914572, 0), (795558578992, 0), (164088784102, 0), (164066640669, 0), (491605717811, 0)], 589492751847091200), ([(385675304078, 0), (293783053715, 0), (902928070122, 0), (980732181352, 0), (587565728358, 0)], 494338714926333003), ([(310770274514, 0), (835042220115, 0), (290247213323, 0), (1089590246061, 0), (570572644393, 0)], 266905424814151707), ([(432829445637, 0), (263903930843, 0), (807456227510, 0), (807462966391, 0), (527807574818, 0)], 263197037635488675), ([(839052597935, 0), (854669434475, 0), (281447454337, 0), (127852284545, 0), (609827572344, 0)], 153489202240731075)], [], [[], [], [], [], []]⟩
  groups := [([] : List TChild), ([] : List TChild), ([] : List TChild), ([] : List TChild), node12g4, node12g5, node12g6, node12g7, node12g8]

theorem node12_core : (rootS node12.h1 && nodeCore node12) = true := by decide +kernel

end Gen6.Top
