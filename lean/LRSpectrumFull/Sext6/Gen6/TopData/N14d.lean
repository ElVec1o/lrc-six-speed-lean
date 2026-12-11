import LRSpectrumFull.Sext6.Gen6.TopData.RepH
import LRSpectrumFull.Sext6.Gen6.TopData.N14g4p0
import LRSpectrumFull.Sext6.Gen6.TopData.N14g4p1
import LRSpectrumFull.Sext6.Gen6.TopData.N14g4p2
import LRSpectrumFull.Sext6.Gen6.TopData.N14g5p0
import LRSpectrumFull.Sext6.Gen6.TopData.N14g5p1
import LRSpectrumFull.Sext6.Gen6.TopData.N14g5p2
import LRSpectrumFull.Sext6.Gen6.TopData.N14g5p3
import LRSpectrumFull.Sext6.Gen6.TopData.N14g5p4
import LRSpectrumFull.Sext6.Gen6.TopData.N14g6p0
import LRSpectrumFull.Sext6.Gen6.TopData.N14g6p1
import LRSpectrumFull.Sext6.Gen6.TopData.N14g6p2
import LRSpectrumFull.Sext6.Gen6.TopData.N14g6p3
import LRSpectrumFull.Sext6.Gen6.TopData.N14g7p0
import LRSpectrumFull.Sext6.Gen6.TopData.N14g7p1
import LRSpectrumFull.Sext6.Gen6.TopData.N14g8p0

namespace Gen6.Top

set_option Elab.async false

noncomputable def node14g4 : List TChild := node14g4p0 ++ node14g4p1 ++ node14g4p2

theorem node14g4_ok : node14g4.all (childOK1 repH [2, 2, 2, 1, 0, 0] [[0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 1], [0, -1, 1, 0, 0, 0], [1, -1, 0, 0, 0, 0], [0, 1, 0, -2, 0, 0]]) = true := by
  simp only [node14g4, List.all_append, Bool.and_true, node14g4p0_ok, node14g4p1_ok, node14g4p2_ok]

noncomputable def node14g5 : List TChild := node14g5p0 ++ node14g5p1 ++ node14g5p2 ++ node14g5p3 ++ node14g5p4

theorem node14g5_ok : node14g5.all (childOK1 repH [2, 2, 2, 1, 0, 0] [[0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 1], [0, -1, 1, 0, 0, 0], [1, -1, 0, 0, 0, 0], [0, 1, 0, -2, 0, 0]]) = true := by
  simp only [node14g5, List.all_append, Bool.and_true, node14g5p0_ok, node14g5p1_ok, node14g5p2_ok, node14g5p3_ok, node14g5p4_ok]

noncomputable def node14g6 : List TChild := node14g6p0 ++ node14g6p1 ++ node14g6p2 ++ node14g6p3

theorem node14g6_ok : node14g6.all (childOK1 repH [2, 2, 2, 1, 0, 0] [[0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 1], [0, -1, 1, 0, 0, 0], [1, -1, 0, 0, 0, 0], [0, 1, 0, -2, 0, 0]]) = true := by
  simp only [node14g6, List.all_append, Bool.and_true, node14g6p0_ok, node14g6p1_ok, node14g6p2_ok, node14g6p3_ok]

noncomputable def node14g7 : List TChild := node14g7p0 ++ node14g7p1

theorem node14g7_ok : node14g7.all (childOK1 repH [2, 2, 2, 1, 0, 0] [[0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 1], [0, -1, 1, 0, 0, 0], [1, -1, 0, 0, 0, 0], [0, 1, 0, -2, 0, 0]]) = true := by
  simp only [node14g7, List.all_append, Bool.and_true, node14g7p0_ok, node14g7p1_ok]

noncomputable def node14g8 : List TChild := node14g8p0

theorem node14g8_ok : node14g8.all (childOK1 repH [2, 2, 2, 1, 0, 0] [[0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 1], [0, -1, 1, 0, 0, 0], [1, -1, 0, 0, 0, 0], [0, 1, 0, -2, 0, 0]]) = true := by
  simp only [node14g8, List.all_append, Bool.and_true, node14g8p0_ok]

noncomputable def node14 : TNode where
  h1 := [2, 2, 2, 1, 0, 0]
  b := [[0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 1], [0, -1, 1, 0, 0, 0], [1, -1, 0, 0, 0, 0], [0, 1, 0, -2, 0, 0]]
  e := [0, 0, 0, 1, 0, 0]
  X := [[0, 0, 0, 1, 1], [0, 0, 0, 0, 1], [0, 0, 1, 0, 1], [0, 0, 0, 0, 0], [1, 0, 0, 0, 0], [0, 1, 0, 0, 0]]
  D := 13
  adj := [[13, 0, 0, 0, 0], [0, 13, 0, 0, 0], [0, 0, 9, -4, 1], [0, 0, -4, 9, 1], [0, 0, 1, 1, 3]]
  wn := [9, 9, 9, 12, 13, 13]
  balls := [{ t := [566938930080, 573286370483, 464992427577, 464992490236, 295466569524], r := 330673757 }, { t := [478509634558, 623392745643, 532913640591, 673940577226, 781284226035], r := 284404351 }, { t := [661685059519, 660942806605, 704440864442, 454305973563, 763675418843], r := 248607914 }, { t := [693779569654, 693776401350, 714031397392, 368367087626, 351253291819], r := 217265562 }, { t := [695998626271, 483582340185, 366513941052, 718808092455, 352323789173], r := 215090670 }, { t := [409737627617, 521616409078, 311315630615, 311315843120, 933947998502], r := 150306058 }, { t := [762322763207, 748471190162, 788195539796, 788195893715, 165564188468], r := 150306042 }, { t := [693767275277, 762012286895, 311315308163, 311316020169, 933948098628], r := 150305679 }, { t := [353879779844, 345794181200, 788451242789, 788451049356, 166330569838], r := 150006139 }, { t := [341396705706, 756216822742, 772642943440, 794230008016, 162079962532], r := 143223744 }]
  box := [4, 4, 5, 5, 9]
  fast := ⟨[(13, 0, 0, 0), (0, 0, 0, 1), (0, 0, 0, 2), (0, 0, 0, 3), (0, 0, 0, 4), (13, 0, 1, 1), (0, 0, 1, 2), (0, 0, 1, 3), (0, 0, 1, 4), (9, 0, 2, 2), (0, 8, 2, 3), (2, 0, 2, 4), (9, 0, 3, 3), (2, 0, 3, 4), (3, 0, 4, 4)], [(0, 0), (0, 0), (0, 2), (0, 2), (0, 6)], 13, 1, 35427823276192395876, 7868689268941730611200, 507, 169, 554555243715893395456, 351, [([(566938930080, 0), (573286370483, 0), (464992427577, 0), (464992490236, 0), (295466569524, 0)], 2952318606349366323), ([(478509634558, 0), (623392745643, 0), (532913640591, 0), (673940577226, 0), (781284226035, 0)], 2183917541428742427), ([(661685059519, 0), (660942806605, 0), (704440864442, 0), (454305973563, 0), (763675418843, 0)], 1668759162392647692), ([(693779569654, 0), (693776401350, 0), (714031397392, 0), (368367087626, 0), (351253291819, 0)], 1274516759641747788), ([(695998626271, 0), (483582340185, 0), (366513941052, 0), (718808092455, 0), (352323789173, 0)], 1249127900668320300), ([(409737627617, 0), (521616409078, 0), (311315630615, 0), (311315843120, 0), (933947998502, 0)], 609981598930482828), ([(762322763207, 0), (748471190162, 0), (788195539796, 0), (788195893715, 0), (165564188468, 0)], 609981469066055628), ([(693767275277, 0), (762012286895, 0), (311315308163, 0), (311316020169, 0), (933948098628, 0)], 609978522770578107), ([(353879779844, 0), (345794181200, 0), (788451242789, 0), (788451049356, 0), (166330569838, 0)], 607549726917557667), ([(341396705706, 0), (756216822742, 0), (772642943440, 0), (794230008016, 0), (162079962532, 0)], 553852102825193472)], [], [[], [], [], [], []]⟩
  groups := [([] : List TChild), ([] : List TChild), ([] : List TChild), ([] : List TChild), node14g4, node14g5, node14g6, node14g7, node14g8]

theorem node14_core : (rootS node14.h1 && nodeCore node14) = true := by decide +kernel

end Gen6.Top
