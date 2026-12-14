import Suite.FranklV22YZB22K5UpperAllQ795To800
import Suite.FranklV22YZB22K5LowerExactP040To300Full
import Suite.FranklV22YZB22K5LowerExactP300To460Q775To800
import Suite.FranklV22YZB22K5LowerGuardedEdge795To800R
import Suite.FranklV22YZB22K5ActualContactWhole

namespace FranklV22YZB22K5ActualAllP795To800
open Set
open FranklV22YZB22K5EntropyContact (GH5)
open FranklV22YZB39ActualSlope (G)
open FranklV22YZEarlyRawTransfer (sourceS)

theorem original_K5_all_p {p q : ℝ}
    (Q : q∈Icc (0.795:ℝ) 0.800) (P : p∈Ioc (0:ℝ) 1) :
    GH5 q p≤G sourceS q p := by
  have QA : q∈Icc (0.700:ℝ) 0.800 := ⟨(by norm_num : (0.700:ℝ)≤0.795).trans Q.1,Q.2⟩
  by_cases LO : p<q^2-0.055
  · by_cases A : p≤(0.30:ℝ)
    · exact (FranklV22YZB22K5LowerExactP040To300Full.original_K5_whole_fit_lower_030 ⟨P.1,A⟩ QA).1.le
    by_cases B : p≤(0.460:ℝ)
    · exact (FranklV22YZB22K5LowerExactP300To460Q775To800.actual_K5_lower_trial_band
        ⟨le_of_not_ge A,B.trans (by norm_num : (0.460:ℝ)≤0.46)⟩
        ⟨(by norm_num : (0.775:ℝ)≤0.795).trans Q.1,Q.2⟩).1.le
    exact (FranklV22YZB22K5LowerGuardedEdge795To800R.actual_K5_lower_guarded_edge
        (le_of_not_ge B) LO Q).le
  by_cases HI : q^2+0.055<p
  · exact (FranklV22YZB22K5UpperAllQ795To800.actual_K5_entire_upper_region Q P.2 HI).le
  exact FranklV22YZB22K5ActualContactWhole.original_K5_full_contact QA ⟨le_of_not_gt LO,le_of_not_gt HI⟩

end FranklV22YZB22K5ActualAllP795To800
#print axioms FranklV22YZB22K5ActualAllP795To800.original_K5_all_p
