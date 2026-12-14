import Suite.FranklV22YZB22K5UpperCommonBand700To705
import Suite.FranklV22YZB22K5UpperCommonBand705To710
import Suite.FranklV22YZB22K5UpperCommonBand710To715
import Suite.FranklV22YZB22K5UpperCommonBand715To720
import Suite.FranklV22YZB22K5UpperCommonBand720To725
import Suite.FranklV22YZB22K5UpperCommonBand725To730
import Suite.FranklV22YZB22K5UpperCommonBand730To735
import Suite.FranklV22YZB22K5UpperCommonBand735To740
import Suite.FranklV22YZB22K5UpperCommonBand740To745
import Suite.FranklV22YZB22K5UpperCommonBand745To750
import Suite.FranklV22YZB22K5UpperCommonBand750To755
import Suite.FranklV22YZB22K5UpperCommonBand755To760
import Suite.FranklV22YZB22K5UpperCommonBand760To765
import Suite.FranklV22YZB22K5UpperCommonBand765To770
import Suite.FranklV22YZB22K5UpperCommonBand770To775
import Suite.FranklV22YZB22K5UpperCommonBand775To780
import Suite.FranklV22YZB22K5UpperCommonBand780To785
import Suite.FranklV22YZB22K5UpperCommonBand785To790
import Suite.FranklV22YZB22K5UpperCommonBand790To795
import Suite.FranklV22YZB22K5UpperCommonBand795To800

namespace FranklV22YZB22K5UpperCommonBandFull
open Set
open FranklV22YZB22K5EntropyContact (GH5)
open FranklV22YZB39ActualSlope (G)
open FranklV22YZEarlyRawTransfer (sourceS)

theorem actual_K5_whole_fit_common_band {p q : ℝ}
    (P : p∈Icc (0.80:ℝ) 0.93) (Q : q∈Icc (0.700:ℝ) 0.800) :
    GH5 q p<G sourceS q p := by
  by_cases H0 : q≤(0.705:ℝ)
  · exact FranklV22YZB22K5UpperCommonBand700To705.actual_K5_all_q_common_band P ⟨Q.1,H0⟩
  by_cases H1 : q≤(0.710:ℝ)
  · exact FranklV22YZB22K5UpperCommonBand705To710.actual_K5_all_q_common_band P ⟨le_of_not_ge H0,H1⟩
  by_cases H2 : q≤(0.715:ℝ)
  · exact FranklV22YZB22K5UpperCommonBand710To715.actual_K5_all_q_common_band P ⟨le_of_not_ge H1,H2⟩
  by_cases H3 : q≤(0.720:ℝ)
  · exact FranklV22YZB22K5UpperCommonBand715To720.actual_K5_all_q_common_band P ⟨le_of_not_ge H2,H3⟩
  by_cases H4 : q≤(0.725:ℝ)
  · exact FranklV22YZB22K5UpperCommonBand720To725.actual_K5_all_q_common_band P ⟨le_of_not_ge H3,H4⟩
  by_cases H5 : q≤(0.730:ℝ)
  · exact FranklV22YZB22K5UpperCommonBand725To730.actual_K5_all_q_common_band P ⟨le_of_not_ge H4,H5⟩
  by_cases H6 : q≤(0.735:ℝ)
  · exact FranklV22YZB22K5UpperCommonBand730To735.actual_K5_all_q_common_band P ⟨le_of_not_ge H5,H6⟩
  by_cases H7 : q≤(0.740:ℝ)
  · exact FranklV22YZB22K5UpperCommonBand735To740.actual_K5_all_q_common_band P ⟨le_of_not_ge H6,H7⟩
  by_cases H8 : q≤(0.745:ℝ)
  · exact FranklV22YZB22K5UpperCommonBand740To745.actual_K5_all_q_common_band P ⟨le_of_not_ge H7,H8⟩
  by_cases H9 : q≤(0.750:ℝ)
  · exact FranklV22YZB22K5UpperCommonBand745To750.actual_K5_all_q_common_band P ⟨le_of_not_ge H8,H9⟩
  by_cases H10 : q≤(0.755:ℝ)
  · exact FranklV22YZB22K5UpperCommonBand750To755.actual_K5_all_q_common_band P ⟨le_of_not_ge H9,H10⟩
  by_cases H11 : q≤(0.760:ℝ)
  · exact FranklV22YZB22K5UpperCommonBand755To760.actual_K5_all_q_common_band P ⟨le_of_not_ge H10,H11⟩
  by_cases H12 : q≤(0.765:ℝ)
  · exact FranklV22YZB22K5UpperCommonBand760To765.actual_K5_all_q_common_band P ⟨le_of_not_ge H11,H12⟩
  by_cases H13 : q≤(0.770:ℝ)
  · exact FranklV22YZB22K5UpperCommonBand765To770.actual_K5_all_q_common_band P ⟨le_of_not_ge H12,H13⟩
  by_cases H14 : q≤(0.775:ℝ)
  · exact FranklV22YZB22K5UpperCommonBand770To775.actual_K5_all_q_common_band P ⟨le_of_not_ge H13,H14⟩
  by_cases H15 : q≤(0.780:ℝ)
  · exact FranklV22YZB22K5UpperCommonBand775To780.actual_K5_all_q_common_band P ⟨le_of_not_ge H14,H15⟩
  by_cases H16 : q≤(0.785:ℝ)
  · exact FranklV22YZB22K5UpperCommonBand780To785.actual_K5_all_q_common_band P ⟨le_of_not_ge H15,H16⟩
  by_cases H17 : q≤(0.790:ℝ)
  · exact FranklV22YZB22K5UpperCommonBand785To790.actual_K5_all_q_common_band P ⟨le_of_not_ge H16,H17⟩
  by_cases H18 : q≤(0.795:ℝ)
  · exact FranklV22YZB22K5UpperCommonBand790To795.actual_K5_all_q_common_band P ⟨le_of_not_ge H17,H18⟩
  · exact FranklV22YZB22K5UpperCommonBand795To800.actual_K5_all_q_common_band P ⟨le_of_not_ge H18,Q.2⟩

end FranklV22YZB22K5UpperCommonBandFull
#print axioms FranklV22YZB22K5UpperCommonBandFull.actual_K5_whole_fit_common_band
