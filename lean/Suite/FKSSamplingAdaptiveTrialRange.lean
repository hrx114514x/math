import Suite.FKSSamplingAdaptiveTrialWidth
import Suite.FKSSamplingExecutableFairHandoff

namespace FKS
open scoped BigOperators
open LeanSuite.SamplingThinning
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1400000
variable {E : Type} [Fintype E]

theorem sampling_adaptive_trial_local_range (y v a g t : ℚ)
    (Y : y∈Set.Icc (0:ℚ) 1) (V : v∈Set.Icc (0:ℚ) 1) (A : a∈Set.Icc (0:ℚ) 1)
    (G : g∈Set.Icc (0:ℚ) 1) (T : t∈Set.Icc (0:ℚ) 1) :
    ∀ z∈samplingAdaptiveTrialLocalReceivers y v a g t,|z|≤4 := by
  let d := max (y+g-v) 0
  let vv := (1-t)*v+t*a
  let dd := max (y+g-vv) 0
  have J : 0≤1-t := by linarith only [T.2]
  have V0 : 0≤(1-t)*v := mul_nonneg J V.1
  have V1 : (1-t)*v≤1-t := mul_le_of_le_one_right J V.2
  have A0 : 0≤t*a := mul_nonneg T.1 A.1
  have A1 : t*a≤t := mul_le_of_le_one_right T.1 A.2
  have W0 : 0≤vv := add_nonneg V0 A0
  have W1 : vv≤1 := by unfold vv; linarith only [V1,A1]
  have D0 : 0≤d := le_max_right _ _
  have D1 : d≤2 := max_le (by linarith only [Y.2,G.2,V.1]) (by norm_num)
  have D0' : 0≤dd := le_max_right _ _
  have D1' : dd≤2 := max_le (by linarith only [Y.2,G.2,W0]) (by norm_num)
  have S : |a-v|≤1 := abs_le.mpr ⟨by linarith only [A.1,V.2],by linarith only [A.2,V.1]⟩
  have DS : |d*(a-v)|≤4 := by
    rw [abs_mul,abs_of_nonneg D0]
    have C := mul_le_mul D1 S (abs_nonneg _) (show (0:ℚ)≤2 by norm_num)
    linarith only [C]
  have SQ : |d^2|≤4 := by
    rw [abs_of_nonneg (sq_nonneg _)]
    exact (pow_le_pow_left₀ D0 D1 2).trans (by norm_num)
  have SQ' : |dd^2|≤4 := by
    rw [abs_of_nonneg (sq_nonneg _)]
    exact (pow_le_pow_left₀ D0' D1' 2).trans (by norm_num)
  intro z H
  change z∈[1-t,y+g,y+g-v,d,v-a,a-v,d*(a-v),d^2,(1-t)*v,t*a,vv,y+g-vv,dd,dd^2] at H
  simp only [List.mem_cons,List.not_mem_nil,or_false] at H
  rcases H with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals first | exact DS | exact SQ | exact SQ' | apply abs_le.mpr
  all_goals constructor <;> linarith only [Y.1,Y.2,V.1,V.2,A.1,A.2,G.1,G.2,T.1,T.2,D0,D1,D0',D1',J,V0,V1,A0,A1,W0,W1]

theorem sampling_adaptive_trial_sum_range {I : Type} (S : Finset I) (f : I→ℚ)
    (F : ∀ i∈S,|f i|≤4) :
    |∑ i∈S,f i|≤4*(S.card:ℚ) := by
  calc
    _ ≤ ∑ i∈S,|f i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ ∈ S,(4:ℚ) := Finset.sum_le_sum F
    _ = _ := by simp only [Finset.sum_const,nsmul_eq_mul,mul_comm]

theorem sampling_adaptive_trial_signed_bits (D N : ℕ) (DP : 0<D) (w : ℚ)
    (W : denominatorGrid D w) (M : |w|≤(N:ℚ)) :
    w.den≤D ∧ w.num.natAbs≤N*D := by
  have Dv := rational_den_dvd_of_grid D DP w W
  have DD := Nat.le_of_dvd DP Dv
  have DDQ : (w.den:ℚ)≤D := by exact_mod_cast DD
  have dP : (0:ℚ)<w.den := by exact_mod_cast w.den_pos
  have A : |(w.num:ℚ)|=|w| * (w.den:ℚ) := by
    calc
      _ = |((w.num:ℚ)/(w.den:ℚ))*(w.den:ℚ)| :=
        congrArg abs (div_mul_cancel₀ _ dP.ne').symm
      _ = _ := by rw [abs_mul,Rat.num_div_den,abs_of_nonneg dP.le]
  have B : |(w.num:ℚ)|≤(N:ℚ)*(D:ℚ) := A.le.trans
      (mul_le_mul M DDQ dP.le (by positivity))
  have C : (w.num.natAbs:ℚ)≤(N:ℚ)*(D:ℚ) := by
    rw [Int.cast_natAbs,Int.cast_abs]
    exact B
  exact ⟨DD,by exact_mod_cast C⟩

#print axioms sampling_adaptive_trial_local_range
#print axioms sampling_adaptive_trial_sum_range
#print axioms sampling_adaptive_trial_signed_bits
end FKS

