import Suite.PrattResumeAPLemma

namespace Pratt
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 1700000

def prattWeightedAPPrimeDyad (Q M : ℕ) (w : ℕ→ℝ) : ℝ :=
  ∑ j∈(Finset.range Q).filter (fun j=>(Q+1+j).Prime),
    w (Q+1+j)*(dyadicPrimeSuccessorCount M (Q+1+j):ℝ)

/-- Literal weighted AP bound on one actual modulus dyad and multiplier
dyad, including the full cost of the sparse exceptional prime rows. -/
theorem pratt_label_weighted_AP_dyad :
    ∃ B A : ℝ,10<B ∧ 0<A ∧ ∀ (Q M : ℕ) (H : ℝ),
      Real.exp (10000+Real.exp 2)≤(Q:ℝ)→0<M →
      let ell := Real.log (Q:ℝ)
      let U := Real.log ell
      let v := Real.log (M:ℝ)
      B*U≤v → v≤2*ell → 1≤H → H≤ell/4 →
      ∀ (w : ℕ→ℝ) (C : ℝ),0≤C →
        (∀ j<Q,(Q+1+j).Prime→0≤w (Q+1+j) ∧ w (Q+1+j)≤C) →
        prattWeightedAPPrimeDyad Q M w ≤
          A*(M:ℝ)*((1+H/v)/ell+1/(v*(1+Real.log (v/U))^2))*
          (∑ j∈(Finset.range Q).filter (fun j=>(Q+1+j).Prime),w (Q+1+j))+
          2*(Q:ℝ)*Real.exp (-H)*((M:ℝ)*C) := by
  obtain ⟨B,A,hB,hA,hAP⟩:=pratt_manuscript_AP_lemma
  refine ⟨B,A,hB,hA,?_⟩
  intro Q M H hQ hM
  dsimp only
  intro hLo hHi hH hH'
  intro w C hC hW
  let ell := Real.log (Q:ℝ)
  let U := Real.log ell
  let v := Real.log (M:ℝ)
  let T := A*(M:ℝ)*((1+H/v)/ell+1/(v*(1+Real.log (v/U))^2))
  let P := (Finset.range Q).filter (fun j=>(Q+1+j).Prime)
  let E := P.filter (fun j=>T<(dyadicPrimeSuccessorCount M (Q+1+j):ℝ))
  have hE : (E.card:ℝ)≤2*(Q:ℝ)*Real.exp (-H) := by
    simpa only [E,P,T,ell,U,v,Finset.filter_filter] using hAP Q M H hQ hM hLo hHi hH hH'
  have hEll : 0<ell := by
    have H := Real.log_le_log (Real.exp_pos (10000+Real.exp 2)) hQ
    rw [Real.log_exp] at H
    unfold ell
    linarith [Real.exp_pos 2]
  have hU : 0<U := Real.log_pos (by
    have H := Real.log_le_log (Real.exp_pos (10000+Real.exp 2)) hQ
    rw [Real.log_exp] at H
    unfold ell
    linarith [Real.exp_pos 2])
  have hv : 0<v := (mul_pos (by linarith) hU).trans_le hLo
  have hH₀ : 0≤H := by linarith
  have hT : 0≤T := by unfold T; positivity
  have hc (r : ℕ) : (dyadicPrimeSuccessorCount M r:ℝ)≤M := by
    have H : dyadicPrimeSuccessorCount M r≤(M:ℤ) := by
      unfold dyadicPrimeSuccessorCount
      calc
        _ ≤ ∑ _m∈Finset.Ioc M (2*M),(1:ℤ) := Finset.sum_le_sum (fun _ _=>by split <;> norm_num)
        _ = _ := by rw [Finset.sum_const,nsmul_eq_mul,Nat.card_Ioc,mul_one]; omega
    exact_mod_cast H
  have hc₀ (r : ℕ) : 0≤(dyadicPrimeSuccessorCount M r:ℝ) := by
    have H : 0≤dyadicPrimeSuccessorCount M r := Finset.sum_nonneg (fun _ _=>by split <;> norm_num)
    exact_mod_cast H
  have hPoint (j : ℕ) (hj : j∈P) :
      w (Q+1+j)*(dyadicPrimeSuccessorCount M (Q+1+j):ℝ) ≤
        T*w (Q+1+j)+(if j∈E then (M:ℝ)*C else 0) := by
    obtain ⟨hj₀,hp⟩:=Finset.mem_filter.mp hj
    have ⟨hW₀,hWC⟩:=hW j (Finset.mem_range.mp hj₀) hp
    by_cases h : j∈E
    · rw [if_pos h]
      have H := mul_le_mul hWC (hc (Q+1+j)) (hc₀ (Q+1+j)) hC
      linarith only [H,mul_nonneg hT hW₀]
    · rw [if_neg h,add_zero,mul_comm T]
      exact mul_le_mul_of_nonneg_left (le_of_not_gt (fun H=>h (Finset.mem_filter.mpr ⟨hj,H⟩))) hW₀
  unfold prattWeightedAPPrimeDyad
  refine (Finset.sum_le_sum hPoint).trans ?_
  rw [Finset.sum_add_distrib,←Finset.mul_sum,←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
  have HE : P.filter (fun j=>j∈E)=E := by
    ext j
    simp only [Finset.mem_filter]
    exact ⟨And.right,fun H=>⟨(Finset.mem_filter.mp H).1,H⟩⟩
  rw [HE]
  exact add_le_add_left (mul_le_mul_of_nonneg_right hE (by positivity)) _

#print axioms pratt_label_weighted_AP_dyad
end
end Pratt
