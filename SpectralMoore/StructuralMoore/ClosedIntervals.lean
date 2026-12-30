module

public import Closed0030
public import Closed0230
public import Closed0422
public import Closed0614
public import Closed0762
public import Closed0854
public import Closed1034
public import Closed1194
public import Closed1302
public import Closed1554
public import Closed1722
public import Closed1914

@[expose] public section
namespace SharpMoore.General

def checkedDegrees : List ℕ := [30, 129, 138, 174, 182, 230, 278, 282, 318, 374, 422, 434, 462, 510, 602, 614, 618, 654, 662, 758, 762, 770, 798, 822, 830, 854, 858, 938, 942, 998, 1034, 1070, 1094, 1118, 1182, 1194, 1218, 1230, 1238, 1290, 1302, 1374, 1382, 1410, 1494, 1554, 1614, 1622, 1670, 1710, 1722, 1742, 1790, 1878, 1902, 1914, 1974, 2030]

theorem closed_intervals (k : ℕ) (hk : k ∈ checkedDegrees) : Plateau k := by
  simp only [checkedDegrees,List.mem_cons,List.not_mem_nil,or_false] at hk
  rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact degree_30
  · exact degree_129
  · exact degree_138
  · exact degree_174
  · exact degree_182
  · exact degree_230
  · exact degree_278
  · exact degree_282
  · exact degree_318
  · exact degree_374
  · exact degree_422
  · exact degree_434
  · exact degree_462
  · exact degree_510
  · exact degree_602
  · exact degree_614
  · exact degree_618
  · exact degree_654
  · exact degree_662
  · exact degree_758
  · exact degree_762
  · exact degree_770
  · exact degree_798
  · exact degree_822
  · exact degree_830
  · exact degree_854
  · exact degree_858
  · exact degree_938
  · exact degree_942
  · exact degree_998
  · exact degree_1034
  · exact degree_1070
  · exact degree_1094
  · exact degree_1118
  · exact degree_1182
  · exact degree_1194
  · exact degree_1218
  · exact degree_1230
  · exact degree_1238
  · exact degree_1290
  · exact degree_1302
  · exact degree_1374
  · exact degree_1382
  · exact degree_1410
  · exact degree_1494
  · exact degree_1554
  · exact degree_1614
  · exact degree_1622
  · exact degree_1670
  · exact degree_1710
  · exact degree_1722
  · exact degree_1742
  · exact degree_1790
  · exact degree_1878
  · exact degree_1902
  · exact degree_1914
  · exact degree_1974
  · exact degree_2030

end SharpMoore.General
