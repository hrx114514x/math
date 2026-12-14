import Suite.FranklV22ThreeCopyEntropyGrouping
import Suite.FranklV22ShiftLateScalar

namespace FranklV22ThreeCopyContinuity
open Real Finset FranklV10Coupling FranklV10ShiftCrossEntropy
open FranklV22ThreeCopyEntropyGrouping
noncomputable section
variable {A : Type*} [Fintype A] [DecidableEq A] [Nonempty A]

/-- A finite-alphabet entropy continuity bound in terms of the actual
disagreement mass of any coupling. Uses a diagonal-plus-uniform
reference, so the term is δ log |A| (no nonempty off-diagonal condition). -/
theorem one_sided (p : A×A→ℝ) (hp : ∀ z,0≤p z) (hm : ∑ z,p z=1) :
    let δ := ∑ z : A×A, if z.1≠z.2 then p z else 0
    (∑ a,entropyTerm (∑ b,p (a,b))) ≤
      (∑ b,entropyTerm (∑ a,p (a,b)))+binEntropy δ+δ*log (Fintype.card A) := by
  dsimp only
  let δ := ∑ z : A×A, if z.1≠z.2 then p z else 0
  let q := fun b => ∑ a,p (a,b)
  let N := (Fintype.card A : ℝ)
  have hN : 0<N := by
    change (0:ℝ)<(Fintype.card A:ℝ)
    exact_mod_cast (Fintype.card_pos : 0<Fintype.card A)
  have hq : ∀ b,0≤q b := fun b => sum_nonneg (fun a _ => hp (a,b))
  have hqT : ∑ b,q b=1 := by
    unfold q
    rw [sum_comm,←Fintype.sum_prod_type]
    exact hm
  have hδ : 0≤δ := sum_nonneg (fun z _ => by split_ifs <;> first | exact hp z | exact le_rfl)
  have hC : (∑ z : A×A, if z.1≠z.2 then 0 else p z)=1-δ := by
    have h := partition_mass p (fun z => z.1≠z.2)
    change δ+_= _ at h
    rw [hm] at h
    linarith only [h]
  have hδ1 : δ≤1 := by
    have hh : 0≤∑ z : A×A, if z.1≠z.2 then 0 else p z :=
      sum_nonneg (fun z _ => by split_ifs <;> first | exact hp z | exact le_rfl)
    rw [hC] at hh
    linarith only [hh]
  let Q := fun z : A×A => q z.2*((if z.1=z.2 then 1-δ else 0)+δ/N)
  have hQ (z : A×A) : 0≤Q z := by
    apply mul_nonneg (hq _)
    apply add_nonneg _ (div_nonneg hδ hN.le)
    split_ifs <;> first | exact sub_nonneg.mpr hδ1 | exact le_rfl
  have hQT : ∑ z,Q z=1 := by
    rw [Fintype.sum_prod_type,sum_comm]
    unfold Q
    simp only [←mul_sum,sum_add_distrib,sum_ite_eq,sum_ite_eq',mem_univ,if_true,sum_const,card_univ,nsmul_eq_mul]
    change (∑ b,q b*(1-δ+N*(δ/N)))=1
    rw [show N*(δ/N)=δ by field_simp]
    simp only [sub_add_cancel,mul_one,hqT]
  let a := fun z : A×A => if z.1≠z.2 then δ/N else 1-δ
  have hcond (z : A×A) (hz : 0<p z) : 0<a z := by
    unfold a
    split_ifs with h
    · have hle : p z≤δ := by
        have hh := single_le_sum (s:=univ) (fun x _ => by
          change 0 ≤ if x.1≠x.2 then p x else 0
          split_ifs <;> first | exact hp x | exact le_rfl) (mem_univ z)
        simpa only [if_pos h] using hh
      exact div_pos (hz.trans_le hle) hN
    · have hle : p z≤1-δ := by
        have hh := single_le_sum (s:=univ) (fun x _ => by
          change 0 ≤ if x.1≠x.2 then 0 else p x
          split_ifs <;> first | exact hp x | exact le_rfl) (mem_univ z)
        simpa only [if_neg h,hC] using hh
      exact hz.trans_le hle
  have haQ (z : A×A) : q z.2*a z≤Q z := by
    unfold a Q
    apply mul_le_mul_of_nonneg_left _ (hq _)
    by_cases h : z.1=z.2
    · simp [h,div_nonneg hδ hN.le]
    · simp [h]
  have hqpos (z : A×A) (hz : 0<p z) : 0<q z.2 :=
    hz.trans_le (single_le_sum (fun b _ => hp (b,z.2)) (mem_univ z.1))
  have hQpos (z : A×A) (hz : 0<p z) : 0<Q z :=
    (mul_pos (hqpos z hz) (hcond z hz)).trans_le (haQ z)
  have hpen (z : A×A) :
      -(p z*log (Q z)) ≤ -(p z*log (q z.2)) + p z*(-log (a z)) := by
    rcases eq_or_lt_of_le (hp z) with he|he
    · simp [←he]
    have h := log_le_log (mul_pos (hqpos z he) (hcond z he)) (haQ z)
    rw [log_mul (hqpos z he).ne' (hcond z he).ne'] at h
    linarith only [mul_le_mul_of_nonneg_left h he.le]
  have he := finite_cross_entropy_dominates (univ : Finset (A×A)) p Q
    (fun x _ => hp x) (fun x _ => hQ x) hm hQT (fun x _ hx => hQpos x hx)
  have hh := sum_le_sum (s:=univ) (fun z _ => hpen z)
  rw [sum_add_distrib] at hh
  have hx : (∑ z : A×A,-(p z*log (q z.2)))=∑ b,entropyTerm (q b) := by
    rw [Fintype.sum_prod_type,sum_comm]
    apply sum_congr rfl
    intro b _
    unfold entropyTerm q
    dsimp only
    rw [sum_neg_distrib,←sum_mul]
  have hpenSum : (∑ z,p z*(-log (a z)))=binEntropy δ+δ*log N := by
    unfold a
    simp_rw [apply_ite (fun t => -log t)]
    rw [partition_cost p (fun z => z.1≠z.2) _ _,hC]
    change -log (δ/N)*δ+ -log (1-δ)*(1-δ)=_
    rw [binEntropy_eq_negMulLog_add_negMulLog_one_sub]
    unfold negMulLog
    by_cases hzero : δ=0
    · simp [hzero]
    · rw [log_div hzero hN.ne']
      ring
  rw [hx,hpenSum] at hh
  exact (joint_entropy_at_least_first p hp).trans (he.trans (hh.trans_eq (by ring)))

end
end FranklV22ThreeCopyContinuity
#print axioms FranklV22ThreeCopyContinuity.one_sided
