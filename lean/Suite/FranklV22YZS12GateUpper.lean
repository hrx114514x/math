import Suite.FranklV22YZS12WeightedSourceGate

namespace FranklV22YZS12GateUpper
open Real Set Finset FranklV22YZS12GateOptimizer FranklV22YZEndpointCompact FranklV22YZEndpointBB
open FranklV22YZEndpointSharpActual FranklV22YZEndpointGibbs FranklV22ShiftEntropyConcave
open scoped BigOperators
theorem displacement_le_omission (t x : ℝ) (ht : t∈Set.Icc (1/2:ℝ) (1/sqrt 2)) (hx : x∈Icc (0:ℝ) 1) :
    displacement t x≤x := by
  have r0 : 0<sqrt (2:ℝ) := sqrt_pos.2 (by norm_num)
  have r1 : 1<sqrt (2:ℝ) := by
    by_contra! H
    have T := pow_le_pow_left₀ r0.le H 2
    norm_num at T
  have t0 : 0<t := lt_of_lt_of_le (by norm_num) ht.1
  have t1 : t<1 := ht.2.trans_lt ((div_lt_iff₀ r0).2 (by linarith only [r1]))
  let θ := (1/2-t^2)/(1-t)^2
  have den : 0<(1-t)^2 := sq_pos_of_pos (sub_pos.mpr t1)
  have θ1 : θ≤1 := by
    apply (div_le_iff₀ den).2
    nlinarith only [sq_nonneg (t-1/2)]
  have L : sqrt θ≤1 := (sqrt_le_iff.mpr ⟨by norm_num,by simpa only [one_pow] using θ1⟩)
  have M : sqrt θ*(1-t)/t≤1 := by
    apply (div_le_iff₀ t0).2
    have T := mul_le_of_le_one_left (sub_nonneg.mpr t1.le) L
    linarith only [T,ht.1]
  exact (min_le_left _ _).trans (mul_le_of_le_one_left hx.1 M)

noncomputable def omissionTable (x v : ℝ) (i : AB) :=
  match i with
  | (false,false) => x^2+v^2
  | (false,true) => x*(1-x)-v^2
  | (true,false) => x*(1-x)-v^2
  | (true,true) => (1-x)^2+v^2

theorem omissionTable_core (x v : ℝ) (hx : x∈Icc (0:ℝ) 1) (hv : 0≤v)
    (hX : v≤x) (hY : v≤1-x) :
    (∀ i,0≤omissionTable x v i) ∧ (∑ i,omissionTable x v i=1) ∧
    push F (omissionTable x v)=om x ∧ push S (omissionTable x v)=om x ∧
    push U (omissionTable x v)=om (x^2+v^2) := by
  have P : 0≤x*(1-x)-v^2 := by
    apply sub_nonneg.mpr
    rw [pow_two]
    exact mul_le_mul hX hY hv hx.1
  refine ⟨?_,?_,?_,?_,?_⟩
  · rintro ⟨a,b⟩
    cases a <;> cases b <;> simp only [omissionTable] <;> first | exact P | positivity
  · simp [Fintype.sum_prod_type,Fintype.sum_bool,omissionTable] <;> ring
  · funext a
    cases a <;> simp [push,F,om,Fintype.sum_prod_type,Fintype.sum_bool,sum_filter,omissionTable] <;> ring
  · funext a
    cases a <;> simp [push,S,om,Fintype.sum_prod_type,Fintype.sum_bool,sum_filter,omissionTable] <;> ring
  · funext a
    cases a <;> simp [push,U,om,Fintype.sum_prod_type,Fintype.sum_bool,sum_filter,omissionTable] <;> ring
#print axioms omissionTable_core

private theorem H_om (x : ℝ) : H (om x)=h x := by
  simp [H,E,om,Fintype.sum_bool,h]
  ring

theorem diagonal_omission_entropy_cap (x v : ℝ) (hx : x∈Icc (0:ℝ) 1)
    (hv : 0≤v) (hX : v≤x) (hY : v≤1-x) :
    (sqrt (h (x^2+v^2)))^2≤2*h x := by
  obtain ⟨N,T,A,B,C⟩ := omissionTable_core x v hx hv hX hY
  have V := pair_entropy_bound (omissionTable x v) N T
  change H (omissionTable x v)≤H (push F (omissionTable x v))+H (push S (omissionTable x v)) at V
  have R := entropy_push_le FranklV22YZEndpointSharpActual.U (omissionTable x v) N
  rw [A,B,H_om] at V
  rw [C,H_om] at R
  have hP : x^2+v^2∈Icc (0:ℝ) 1 :=
    ⟨by positivity,by nlinarith only [pow_le_pow_left₀ hv hY 2,mul_nonneg hx.1 (sub_nonneg.mpr hx.2)]⟩
  have hn : 0≤h (x^2+v^2) := by
    rw [FranklV22ShiftLateScalar.h_eq_bin]
    exact binEntropy_nonneg hP.1 hP.2
  rw [sq_sqrt hn]
  linarith only [V,R]
#print axioms diagonal_omission_entropy_cap

theorem gateFeature_two_entropy (k : Choice) (x : ℝ) (hx : x∈Icc (0:ℝ) 1) :
    (gateFeature k x)^2≤2*h x := by
  cases k with
  | none =>
    simpa [gateFeature,FranklV22YZBreakpoints.g] using
      diagonal_omission_entropy_cap x 0 hx le_rfl hx.1 (sub_nonneg.mpr hx.2)
  | some t =>
    have D := displacement_bounds t.1 x t.2 hx
    exact diagonal_omission_entropy_cap x (displacement t.1 x) hx D.1 (displacement_le_omission t.1 x t.2 hx) D.2

theorem sourceOptimizer_two_entropy {I : Type*} [Fintype I] (w x : I→ℝ)
    (hw : ∀ i,0≤w i) (hW : ∑ i,w i=1) (hx : ∀ i,x i∈Icc (0:ℝ) 1) :
    sourceOptimizer w x≤2*(∑ i,w i*h (x i)) := by
  apply csSup_le
  · exact ⟨_,⟨(none,⟨0,by norm_num⟩),rfl⟩⟩
  · rintro z ⟨⟨d,u⟩,rfl⟩
    exact FranklV22YZGateEnergy.threshold_gate_le_two_entropy w x (fun i=>gateFeature d (x i))
      (fun i=>h (x i)) u hw hW (fun i=>(hx i).2) (fun i=>gateFeature_two_entropy d (x i) (hx i))
#print axioms sourceOptimizer_two_entropy

open FranklV22YZActualConditionalGate
theorem actualWeightedOptimizer_two_entropy {I C : Type*} [Fintype I] [Fintype C] [DecidableEq C]
    (w x : I→ℝ) (topTrace : I→C) (hw : ∀ i,0≤w i) (hW : ∑ i,w i=1) (hx : ∀ i,x i∈Icc (0:ℝ) 1) :
    actualWeightedOptimizer w x topTrace≤2*(∑ i,w i*h (x i)) := by
  unfold actualWeightedOptimizer
  calc
    _ ≤ ∑ k,traceMass w topTrace k*(2*(∑ i,tracePosterior w topTrace k i*h (x i))) := by
      apply sum_le_sum
      intro k _
      exact mul_le_mul_of_nonneg_left
        (sourceOptimizer_two_entropy (tracePosterior w topTrace k) x
           (tracePosterior_nonneg w topTrace hw k) (tracePosterior_total w topTrace hW k) hx)
        (traceMass_nonneg w topTrace hw k)
    _ = _ := by
      simp_rw [mul_left_comm (traceMass _ _ _) 2,←mul_sum]
      congr 1
      simp_rw [mul_sum,←mul_assoc]
      rw [sum_comm]
      simp_rw [←sum_mul,tracePosterior_reassembles w topTrace hw]
#print axioms actualWeightedOptimizer_two_entropy
end FranklV22YZS12GateUpper
