import Suite.FranklV22YZAffineUpperSquare
namespace FranklV22YZSharpAffineNewDual
open Real Set Finset FranklV22YZEndpointGibbs FranklV22YZEndpointSharpActual
open FranklV22YZEndpointCompact FranklV22YZEndpointBB
open scoped BigOperators
theorem arbitrary_dual_lower (x y : ℝ) (hx : x∈Ioo (0:ℝ) 1) (hy : y∈Ioo (0:ℝ) 1)
    (z : AB→ℝ) (c : ℝ)
    (hZ : ∀ t : Choices, log (Z (Q x y) (fun i=>z i-assigned x y i.1 i.2 (true,true) t))≤c) :
    E (Q x y) z-c≤Jsharp2 x y := by
  apply le_csInf (raw_mixtures_nonempty _ _ ⟨hx.1.le,hx.2.le⟩ ⟨hy.1.le,hy.2.le⟩)
  rintro v ⟨n,w,p,hw,hW,hp,hpt,hQ,hSup,rfl⟩
  have B : ∑ j,w j*E (p j) z=E (Q x y) z := by
    simp_rw [E,mul_sum,←mul_assoc]
    rw [sum_comm]
    simp_rw [←sum_mul,hQ]
  calc
    _ = ∑ j,w j*(E (p j) z-c) := by
      simp_rw [mul_sub]
      rw [sum_sub_distrib,B,←sum_mul,hW,one_mul]
    _ ≤ _ := by
      apply sum_le_sum
      intro j _
      apply mul_le_mul_of_nonneg_left _ (hw j)
      obtain ⟨t,ht⟩ := actual_choice_budget x y hx hy (p j) (hp j) (hpt j)
      have A := (log_moment_bound (p j) (Q x y) (fun i=>z i-assigned x y i.1 i.2 (true,true) t)
        (hp j) (hpt j) (Q_positive x y hx hy)).trans (add_le_add_right (hZ t) _)
      have R := rawR_nonneg (p j) (Q x y) (hp j) (hpt j) (Q_positive x y hx hy) (Q_total x y)
      simp_rw [E,mul_sub,sum_sub_distrib] at A
      simp_rw [E] at ht ⊢
      linarith only [A,ht,R]
#print axioms arbitrary_dual_lower


theorem density_dual_lower (x y : ℝ) (hx : x∈Ioo (0:ℝ) 1) (hy : y∈Ioo (0:ℝ) 1)
    (d : AB→ℝ) (hd : ∀ i,0<d i)
    (hD : ∀ t : Choices, (∑ i, Q x y i * (d i/exp (assigned x y i.1 i.2 (true,true) t)))≤1) :
    E (Q x y) (fun i=>log (d i))≤Jsharp2 x y := by
  have T := arbitrary_dual_lower x y hx hy (fun i=>log (d i)) 0 ?_
  · simpa only [sub_zero] using T
  · intro t
    rw [←log_one]
    apply log_le_log
    · apply sum_pos
      · intro i _
        exact mul_pos (Q_positive _ _ hx hy i) (exp_pos _)
      · exact ⟨(false,false),mem_univ _⟩
    · unfold Z
      simp_rw [exp_sub,exp_log (hd _)]
      exact hD t
#print axioms density_dual_lower
noncomputable def density (i : AB) : ℝ :=
  if i=(false,false) then 3 else if i=(true,true) then 3/2 else 1
theorem density_witness_at_affine_gap : (0.3:ℝ)≤Jsharp2 0.63 0.31 := by
  have pos (i : AB) : 0<density i := by unfold density; split_ifs <;> norm_num
  have H := density_dual_lower (0.63:ℝ) 0.31 (by norm_num) (by norm_num) density pos ?_
  swap
  · rintro ⟨a,b⟩
    cases a <;> cases b <;>
      norm_num [Q,q,om,assigned,fA,fB,condUnion,unionPr,density,Fintype.sum_prod_type,
        Fintype.sum_bool,exp_add,exp_neg,exp_log]
  have U : (1.09:ℝ)≤log 3 := by
    have L := (FranklV22ShiftRatLog.directed_log 3 (by native_decide) (by native_decide)).1
    have R : ((1.09:ℚ):ℝ) ≤ (FranklV22ShiftRatLog.lower 3:ℝ) := Rat.cast_le.mpr (show (1.09:ℚ)≤FranklV22ShiftRatLog.lower 3 by native_decide)
    norm_num at L R ⊢
    exact R.trans L
  have V : (0.40:ℝ)≤log (3/2) := by
    have L := (FranklV22ShiftRatLog.directed_log (3/2) (by native_decide) (by native_decide)).1
    have R : ((0.40:ℚ):ℝ) ≤ (FranklV22ShiftRatLog.lower (3/2):ℝ) := Rat.cast_le.mpr (show (0.40:ℚ)≤FranklV22ShiftRatLog.lower (3/2) by native_decide)
    norm_num at L R ⊢
    exact R.trans L
  norm_num [E,Q,q,om,density,Fintype.sum_prod_type,Fintype.sum_bool] at H
  linarith only [H,U,V]
#print axioms density_witness_at_affine_gap
end FranklV22YZSharpAffineNewDual
