import Suite.FranklV22YZB22K5LowerExactP040To300Full
import Suite.FranklV22YZB22K5LowerExactP300To400Q700To725
import Suite.FranklV22YZB22K5LowerExactP300To420Q725To750Fast
import Suite.FranklV22YZB22K5LowerExactP300To440Q750To775Fast
import Suite.FranklV22YZB22K5LowerExactP300To460Q775To800
import Suite.FranklV22YZB22K5LowerGuardedEdge700To705R
import Suite.FranklV22YZB22K5LowerGuardedEdge705To710R
import Suite.FranklV22YZB22K5LowerGuardedEdge710To715R
import Suite.FranklV22YZB22K5LowerGuardedEdge715To720R
import Suite.FranklV22YZB22K5LowerGuardedEdge720To725R
import Suite.FranklV22YZB22K5LowerGuardedEdge725To730R
import Suite.FranklV22YZB22K5LowerGuardedEdge730To735R
import Suite.FranklV22YZB22K5LowerGuardedEdge735To740R
import Suite.FranklV22YZB22K5LowerGuardedEdge740To745RFast
import Suite.FranklV22YZB22K5LowerGuardedEdge745To750R
import Suite.FranklV22YZB22K5LowerGuardedEdge750To755R
import Suite.FranklV22YZB22K5LowerGuardedEdge755To760R
import Suite.FranklV22YZB22K5LowerGuardedEdge760To765R
import Suite.FranklV22YZB22K5LowerGuardedEdge765To770R
import Suite.FranklV22YZB22K5LowerGuardedEdge770To775R
import Suite.FranklV22YZB22K5LowerGuardedEdge775To780R
import Suite.FranklV22YZB22K5LowerGuardedEdge780To785R
import Suite.FranklV22YZB22K5LowerGuardedEdge785To790R
import Suite.FranklV22YZB22K5LowerGuardedEdge790To795R
import Suite.FranklV22YZB22K5LowerGuardedEdge795To800R

namespace FranklV22YZB22K5LowerAllQ
open Set
open FranklV22YZB22K5EntropyContact (GH5)
open FranklV22YZB39ActualSlope (G)
open FranklV22YZEarlyRawTransfer (sourceS)
set_option maxHeartbeats 1900000

private theorem join_piece {p q cut : ℝ}
    (Q : q∈Icc (0.700:ℝ) 0.800) (P : 0<p)
    (A : (0.30:ℝ)≤p → p≤cut → GH5 q p<G sourceS q p)
    (B : cut≤p → GH5 q p<G sourceS q p) : GH5 q p<G sourceS q p := by
  by_cases E : p≤(0.30:ℝ)
  · exact (FranklV22YZB22K5LowerExactP040To300Full.original_K5_whole_fit_lower_030 ⟨P,E⟩ Q).1
  by_cases F : p≤cut
  · exact A (le_of_not_ge E) F
  exact B (le_of_not_ge F)

theorem actual_K5_whole_fit_lower_region {p q : ℝ}
    (Q : q∈Icc (0.700:ℝ) 0.800) (P : 0<p) (O : p<q^2-0.055) :
    GH5 q p<G sourceS q p := by
  by_cases H700 : q≤(0.705:ℝ)
  · refine join_piece (cut:=0.400) Q P ?_ ?_
    · intro U V
      have W : q∈Icc (0.700:ℝ) 0.725 :=
        ⟨(by norm_num : (0.700:ℝ)≤0.700).trans (Q.1),H700.trans (by norm_num : (0.705:ℝ)≤0.725)⟩
      exact (FranklV22YZB22K5LowerExactP300To400Q700To725.actual_K5_lower_trial_band
        ⟨U,V.trans (by norm_num : (0.400:ℝ)≤0.40)⟩ W).1
    · intro V
      exact FranklV22YZB22K5LowerGuardedEdge700To705R.actual_K5_lower_guarded_edge V O ⟨Q.1,H700⟩
  by_cases H705 : q≤(0.710:ℝ)
  · refine join_piece (cut:=0.400) Q P ?_ ?_
    · intro U V
      have W : q∈Icc (0.700:ℝ) 0.725 :=
        ⟨(by norm_num : (0.700:ℝ)≤0.705).trans (le_of_not_ge H700),H705.trans (by norm_num : (0.710:ℝ)≤0.725)⟩
      exact (FranklV22YZB22K5LowerExactP300To400Q700To725.actual_K5_lower_trial_band
        ⟨U,V.trans (by norm_num : (0.400:ℝ)≤0.40)⟩ W).1
    · intro V
      exact FranklV22YZB22K5LowerGuardedEdge705To710R.actual_K5_lower_guarded_edge V O ⟨le_of_not_ge H700,H705⟩
  by_cases H710 : q≤(0.715:ℝ)
  · refine join_piece (cut:=0.400) Q P ?_ ?_
    · intro U V
      have W : q∈Icc (0.700:ℝ) 0.725 :=
        ⟨(by norm_num : (0.700:ℝ)≤0.710).trans (le_of_not_ge H705),H710.trans (by norm_num : (0.715:ℝ)≤0.725)⟩
      exact (FranklV22YZB22K5LowerExactP300To400Q700To725.actual_K5_lower_trial_band
        ⟨U,V.trans (by norm_num : (0.400:ℝ)≤0.40)⟩ W).1
    · intro V
      exact FranklV22YZB22K5LowerGuardedEdge710To715R.actual_K5_lower_guarded_edge V O ⟨le_of_not_ge H705,H710⟩
  by_cases H715 : q≤(0.720:ℝ)
  · refine join_piece (cut:=0.400) Q P ?_ ?_
    · intro U V
      have W : q∈Icc (0.700:ℝ) 0.725 :=
        ⟨(by norm_num : (0.700:ℝ)≤0.715).trans (le_of_not_ge H710),H715.trans (by norm_num : (0.720:ℝ)≤0.725)⟩
      exact (FranklV22YZB22K5LowerExactP300To400Q700To725.actual_K5_lower_trial_band
        ⟨U,V.trans (by norm_num : (0.400:ℝ)≤0.40)⟩ W).1
    · intro V
      exact FranklV22YZB22K5LowerGuardedEdge715To720R.actual_K5_lower_guarded_edge V O ⟨le_of_not_ge H710,H715⟩
  by_cases H720 : q≤(0.725:ℝ)
  · refine join_piece (cut:=0.400) Q P ?_ ?_
    · intro U V
      have W : q∈Icc (0.700:ℝ) 0.725 :=
        ⟨(by norm_num : (0.700:ℝ)≤0.720).trans (le_of_not_ge H715),H720.trans (by norm_num : (0.725:ℝ)≤0.725)⟩
      exact (FranklV22YZB22K5LowerExactP300To400Q700To725.actual_K5_lower_trial_band
        ⟨U,V.trans (by norm_num : (0.400:ℝ)≤0.40)⟩ W).1
    · intro V
      exact FranklV22YZB22K5LowerGuardedEdge720To725R.actual_K5_lower_guarded_edge V O ⟨le_of_not_ge H715,H720⟩
  by_cases H725 : q≤(0.730:ℝ)
  · refine join_piece (cut:=0.420) Q P ?_ ?_
    · intro U V
      have W : q∈Icc (0.725:ℝ) 0.750 :=
        ⟨(by norm_num : (0.725:ℝ)≤0.725).trans (le_of_not_ge H720),H725.trans (by norm_num : (0.730:ℝ)≤0.750)⟩
      exact (FranklV22YZB22K5LowerExactP300To420Q725To750Fast.actual_K5_lower_trial_band
        ⟨U,V.trans (by norm_num : (0.420:ℝ)≤0.42)⟩ W).1
    · intro V
      exact FranklV22YZB22K5LowerGuardedEdge725To730R.actual_K5_lower_guarded_edge V O ⟨le_of_not_ge H720,H725⟩
  by_cases H730 : q≤(0.735:ℝ)
  · refine join_piece (cut:=0.420) Q P ?_ ?_
    · intro U V
      have W : q∈Icc (0.725:ℝ) 0.750 :=
        ⟨(by norm_num : (0.725:ℝ)≤0.730).trans (le_of_not_ge H725),H730.trans (by norm_num : (0.735:ℝ)≤0.750)⟩
      exact (FranklV22YZB22K5LowerExactP300To420Q725To750Fast.actual_K5_lower_trial_band
        ⟨U,V.trans (by norm_num : (0.420:ℝ)≤0.42)⟩ W).1
    · intro V
      exact FranklV22YZB22K5LowerGuardedEdge730To735R.actual_K5_lower_guarded_edge V O ⟨le_of_not_ge H725,H730⟩
  by_cases H735 : q≤(0.740:ℝ)
  · refine join_piece (cut:=0.420) Q P ?_ ?_
    · intro U V
      have W : q∈Icc (0.725:ℝ) 0.750 :=
        ⟨(by norm_num : (0.725:ℝ)≤0.735).trans (le_of_not_ge H730),H735.trans (by norm_num : (0.740:ℝ)≤0.750)⟩
      exact (FranklV22YZB22K5LowerExactP300To420Q725To750Fast.actual_K5_lower_trial_band
        ⟨U,V.trans (by norm_num : (0.420:ℝ)≤0.42)⟩ W).1
    · intro V
      exact FranklV22YZB22K5LowerGuardedEdge735To740R.actual_K5_lower_guarded_edge V O ⟨le_of_not_ge H730,H735⟩
  by_cases H740 : q≤(0.745:ℝ)
  · refine join_piece (cut:=0.420) Q P ?_ ?_
    · intro U V
      have W : q∈Icc (0.725:ℝ) 0.750 :=
        ⟨(by norm_num : (0.725:ℝ)≤0.740).trans (le_of_not_ge H735),H740.trans (by norm_num : (0.745:ℝ)≤0.750)⟩
      exact (FranklV22YZB22K5LowerExactP300To420Q725To750Fast.actual_K5_lower_trial_band
        ⟨U,V.trans (by norm_num : (0.420:ℝ)≤0.42)⟩ W).1
    · intro V
      exact FranklV22YZB22K5LowerGuardedEdge740To745RFast.actual_K5_lower_guarded_edge V O ⟨le_of_not_ge H735,H740⟩
  by_cases H745 : q≤(0.750:ℝ)
  · refine join_piece (cut:=0.420) Q P ?_ ?_
    · intro U V
      have W : q∈Icc (0.725:ℝ) 0.750 :=
        ⟨(by norm_num : (0.725:ℝ)≤0.745).trans (le_of_not_ge H740),H745.trans (by norm_num : (0.750:ℝ)≤0.750)⟩
      exact (FranklV22YZB22K5LowerExactP300To420Q725To750Fast.actual_K5_lower_trial_band
        ⟨U,V.trans (by norm_num : (0.420:ℝ)≤0.42)⟩ W).1
    · intro V
      exact FranklV22YZB22K5LowerGuardedEdge745To750R.actual_K5_lower_guarded_edge V O ⟨le_of_not_ge H740,H745⟩
  by_cases H750 : q≤(0.755:ℝ)
  · refine join_piece (cut:=0.440) Q P ?_ ?_
    · intro U V
      have W : q∈Icc (0.750:ℝ) 0.775 :=
        ⟨(by norm_num : (0.750:ℝ)≤0.750).trans (le_of_not_ge H745),H750.trans (by norm_num : (0.755:ℝ)≤0.775)⟩
      exact (FranklV22YZB22K5LowerExactP300To440Q750To775Fast.actual_K5_lower_trial_band
        ⟨U,V.trans (by norm_num : (0.440:ℝ)≤0.44)⟩ W).1
    · intro V
      exact FranklV22YZB22K5LowerGuardedEdge750To755R.actual_K5_lower_guarded_edge V O ⟨le_of_not_ge H745,H750⟩
  by_cases H755 : q≤(0.760:ℝ)
  · refine join_piece (cut:=0.440) Q P ?_ ?_
    · intro U V
      have W : q∈Icc (0.750:ℝ) 0.775 :=
        ⟨(by norm_num : (0.750:ℝ)≤0.755).trans (le_of_not_ge H750),H755.trans (by norm_num : (0.760:ℝ)≤0.775)⟩
      exact (FranklV22YZB22K5LowerExactP300To440Q750To775Fast.actual_K5_lower_trial_band
        ⟨U,V.trans (by norm_num : (0.440:ℝ)≤0.44)⟩ W).1
    · intro V
      exact FranklV22YZB22K5LowerGuardedEdge755To760R.actual_K5_lower_guarded_edge V O ⟨le_of_not_ge H750,H755⟩
  by_cases H760 : q≤(0.765:ℝ)
  · refine join_piece (cut:=0.440) Q P ?_ ?_
    · intro U V
      have W : q∈Icc (0.750:ℝ) 0.775 :=
        ⟨(by norm_num : (0.750:ℝ)≤0.760).trans (le_of_not_ge H755),H760.trans (by norm_num : (0.765:ℝ)≤0.775)⟩
      exact (FranklV22YZB22K5LowerExactP300To440Q750To775Fast.actual_K5_lower_trial_band
        ⟨U,V.trans (by norm_num : (0.440:ℝ)≤0.44)⟩ W).1
    · intro V
      exact FranklV22YZB22K5LowerGuardedEdge760To765R.actual_K5_lower_guarded_edge V O ⟨le_of_not_ge H755,H760⟩
  by_cases H765 : q≤(0.770:ℝ)
  · refine join_piece (cut:=0.440) Q P ?_ ?_
    · intro U V
      have W : q∈Icc (0.750:ℝ) 0.775 :=
        ⟨(by norm_num : (0.750:ℝ)≤0.765).trans (le_of_not_ge H760),H765.trans (by norm_num : (0.770:ℝ)≤0.775)⟩
      exact (FranklV22YZB22K5LowerExactP300To440Q750To775Fast.actual_K5_lower_trial_band
        ⟨U,V.trans (by norm_num : (0.440:ℝ)≤0.44)⟩ W).1
    · intro V
      exact FranklV22YZB22K5LowerGuardedEdge765To770R.actual_K5_lower_guarded_edge V O ⟨le_of_not_ge H760,H765⟩
  by_cases H770 : q≤(0.775:ℝ)
  · refine join_piece (cut:=0.440) Q P ?_ ?_
    · intro U V
      have W : q∈Icc (0.750:ℝ) 0.775 :=
        ⟨(by norm_num : (0.750:ℝ)≤0.770).trans (le_of_not_ge H765),H770.trans (by norm_num : (0.775:ℝ)≤0.775)⟩
      exact (FranklV22YZB22K5LowerExactP300To440Q750To775Fast.actual_K5_lower_trial_band
        ⟨U,V.trans (by norm_num : (0.440:ℝ)≤0.44)⟩ W).1
    · intro V
      exact FranklV22YZB22K5LowerGuardedEdge770To775R.actual_K5_lower_guarded_edge V O ⟨le_of_not_ge H765,H770⟩
  by_cases H775 : q≤(0.780:ℝ)
  · refine join_piece (cut:=0.460) Q P ?_ ?_
    · intro U V
      have W : q∈Icc (0.775:ℝ) 0.800 :=
        ⟨(by norm_num : (0.775:ℝ)≤0.775).trans (le_of_not_ge H770),H775.trans (by norm_num : (0.780:ℝ)≤0.800)⟩
      exact (FranklV22YZB22K5LowerExactP300To460Q775To800.actual_K5_lower_trial_band
        ⟨U,V.trans (by norm_num : (0.460:ℝ)≤0.46)⟩ W).1
    · intro V
      exact FranklV22YZB22K5LowerGuardedEdge775To780R.actual_K5_lower_guarded_edge V O ⟨le_of_not_ge H770,H775⟩
  by_cases H780 : q≤(0.785:ℝ)
  · refine join_piece (cut:=0.460) Q P ?_ ?_
    · intro U V
      have W : q∈Icc (0.775:ℝ) 0.800 :=
        ⟨(by norm_num : (0.775:ℝ)≤0.780).trans (le_of_not_ge H775),H780.trans (by norm_num : (0.785:ℝ)≤0.800)⟩
      exact (FranklV22YZB22K5LowerExactP300To460Q775To800.actual_K5_lower_trial_band
        ⟨U,V.trans (by norm_num : (0.460:ℝ)≤0.46)⟩ W).1
    · intro V
      exact FranklV22YZB22K5LowerGuardedEdge780To785R.actual_K5_lower_guarded_edge V O ⟨le_of_not_ge H775,H780⟩
  by_cases H785 : q≤(0.790:ℝ)
  · refine join_piece (cut:=0.460) Q P ?_ ?_
    · intro U V
      have W : q∈Icc (0.775:ℝ) 0.800 :=
        ⟨(by norm_num : (0.775:ℝ)≤0.785).trans (le_of_not_ge H780),H785.trans (by norm_num : (0.790:ℝ)≤0.800)⟩
      exact (FranklV22YZB22K5LowerExactP300To460Q775To800.actual_K5_lower_trial_band
        ⟨U,V.trans (by norm_num : (0.460:ℝ)≤0.46)⟩ W).1
    · intro V
      exact FranklV22YZB22K5LowerGuardedEdge785To790R.actual_K5_lower_guarded_edge V O ⟨le_of_not_ge H780,H785⟩
  by_cases H790 : q≤(0.795:ℝ)
  · refine join_piece (cut:=0.460) Q P ?_ ?_
    · intro U V
      have W : q∈Icc (0.775:ℝ) 0.800 :=
        ⟨(by norm_num : (0.775:ℝ)≤0.790).trans (le_of_not_ge H785),H790.trans (by norm_num : (0.795:ℝ)≤0.800)⟩
      exact (FranklV22YZB22K5LowerExactP300To460Q775To800.actual_K5_lower_trial_band
        ⟨U,V.trans (by norm_num : (0.460:ℝ)≤0.46)⟩ W).1
    · intro V
      exact FranklV22YZB22K5LowerGuardedEdge790To795R.actual_K5_lower_guarded_edge V O ⟨le_of_not_ge H785,H790⟩
  refine join_piece (cut:=0.460) Q P ?_ ?_
  · intro U V
    have W : q∈Icc (0.775:ℝ) 0.800 :=
      ⟨(by norm_num : (0.775:ℝ)≤0.795).trans (le_of_not_ge H790),Q.2.trans (by norm_num : (0.800:ℝ)≤0.800)⟩
    exact (FranklV22YZB22K5LowerExactP300To460Q775To800.actual_K5_lower_trial_band
      ⟨U,V.trans (by norm_num : (0.460:ℝ)≤0.46)⟩ W).1
  · intro V
    exact FranklV22YZB22K5LowerGuardedEdge795To800R.actual_K5_lower_guarded_edge V O ⟨le_of_not_ge H790,Q.2⟩

end FranklV22YZB22K5LowerAllQ
#print axioms FranklV22YZB22K5LowerAllQ.actual_K5_whole_fit_lower_region
