import Suite.PrattResumeLabelMarkedLawSource

namespace Pratt
open Filter
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 2400000

def prattLabelShiftedPrimeDyad (q X : ℕ) : Finset ℕ :=
  (Finset.Icc (X+1) (2*X)).filter (fun p=>p.Prime ∧ q∣p-1)

/-- The marked-law argument alone supplies the dyadic prime number
theorem in the fixed residue 1 modulo each prime q, with power saving. -/
theorem pratt_label_fixed_shifted_prime_dyad (H : PrattLabelsExternalH)
    (q : ℕ) (hq : q.Prime) (a : ℝ) (ha : 0<a) (ha' : a<1/2) :
    ∃ K : ℝ,0<K ∧ ∀ᶠ X : ℕ in atTop,let U := Real.log (X:ℝ)
      |((prattLabelShiftedPrimeDyad q X).card:ℝ)-((X:ℝ)/U)/((q:ℝ)-1)|≤
        K*(X:ℝ)*U^(-1-a) := by
  obtain ⟨K,hK,HK⟩:=pratt_labels_marked_divisors_source H a (1+a) ha ha' (by linarith)
  have hLog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  refine ⟨3*K,by positivity,?_⟩
  filter_upwards [HK,hLog.eventually (eventually_ge_atTop (max 4 (2*Real.log (q:ℝ))))] with X HX HU
  dsimp only
  let U := Real.log (X:ℝ)
  let s := Real.sqrt U
  let D := prattLabelSourceCutoff X
  let P := (Finset.Icc (X+1) (2*X)).filter Nat.Prime
  let W (d : ℕ) : ℝ := if d=q then 1 else 0
  have hU : 4≤U := (le_max_left _ _).trans HU
  have hUq : 2*Real.log (q:ℝ)≤U := (le_max_right _ _).trans HU
  have hUp : 0<U := by linarith
  have hU1 : 1≤U := by linarith
  have hs : 0≤s := Real.sqrt_nonneg _
  have hSq : s^2=U := Real.sq_sqrt hUp.le
  have hs₂ : 2≤s := by
    simpa only [Real.sqrt_sq (by norm_num : (0:ℝ)≤2)] using
      Real.sqrt_le_sqrt (show (2:ℝ)^2≤U by linarith)
  have hsU : s≤U/2 := by nlinarith only [hSq,mul_nonneg hs (show 0≤s-2 by linarith)]
  have hX : (0:ℝ)<X := by
    by_contra h
    have H : X=0 := Nat.eq_zero_of_le_zero (by exact_mod_cast le_of_not_gt h)
    change 4≤Real.log (X:ℝ) at hU
    rw [H,Nat.cast_zero,Real.log_zero] at hU
    norm_num at hU
  have hqp : (0:ℝ)<q := by exact_mod_cast hq.pos
  have hqR : 1≤(q:ℝ) := by exact_mod_cast hq.one_lt.le
  have hDq : q∈D := by
    apply Finset.mem_Icc.mpr
    refine ⟨hq.pos,Nat.le_floor ?_⟩
    change (q:ℝ)≤(X:ℝ)*Real.exp (-s)
    have H := (Real.exp_le_exp.mpr (show Real.log (q:ℝ)≤U-s by linarith only [hUq,hsU]))
    rw [Real.exp_log hqp,sub_eq_add_neg,Real.exp_add,Real.exp_log hX] at H
    exact H
  have hSupp (d : ℕ) (h : W d≠0) : d∈D ∧ prattLabelSourceShape d := by
    have H : d=q := by
      by_contra H
      exact h (if_neg H)
    subst d
    exact ⟨hDq,Or.inl hq⟩
  have hW (d : ℕ) : |W d|≤U^3 := by
    have H : 1≤U^3 := one_le_pow₀ hU1
    unfold W
    split <;> norm_num <;> linarith
  have hH := HX W hW hSupp
  have hMain : (∑ d∈D,W d/(d.totient:ℝ))=1/((q:ℝ)-1) := by
    rw [Finset.sum_eq_single_of_mem q hDq]
    · rw [show W q=1 from if_pos rfl,Nat.totient_prime hq,Nat.cast_sub hq.one_lt.le,Nat.cast_one]
    · intro b hb hne
      rw [show W b=0 from if_neg hne,zero_div]
  have hBud : (∑ d∈D,|W d|/((d:ℝ)*Real.log ((X:ℝ)/d)))≤2/U := by
    rw [Finset.sum_eq_single_of_mem q hDq]
    · rw [show W q=1 from if_pos rfl,abs_one,Real.log_div hX.ne' hqp.ne']
      have hh : U/2≤U-Real.log (q:ℝ) := by linarith only [hUq]
      have hh' : U≤2*((q:ℝ)*(U-Real.log (q:ℝ))) := by
        have H := le_mul_of_one_le_left (show 0≤U-Real.log (q:ℝ) by linarith) hqR
        linarith only [hh,H]
      exact (div_le_div_iff₀ (mul_pos hqp (by linarith)) hUp).mpr (by linarith)
    · intro b hb hne
      rw [show W b=0 from if_neg hne,abs_zero,zero_div]
  have hCount : (∑ p∈P,∑ d∈(p-1).divisors,W d)=
      ((prattLabelShiftedPrimeDyad q X).card:ℝ) := by
    have E (p : ℕ) (hp : p∈P) :
        (∑ d∈(p-1).divisors,W d)=if q∣p-1 then 1 else 0 := by
      have hp₀ : p-1≠0 := by have H := (Finset.mem_filter.mp hp).2.two_le; omega
      by_cases h : q∣p-1
      · rw [if_pos h,Finset.sum_eq_single_of_mem q (Nat.mem_divisors.mpr ⟨h,hp₀⟩)]
        · exact if_pos rfl
        · intro b hb hne
          exact if_neg hne
      · rw [if_neg h]
        apply Finset.sum_eq_zero
        intro b hb
        exact if_neg (fun H=>h ((Nat.mem_divisors.mp (H ▸ hb)).1))
    have HE : (∑ p∈P,∑ d∈(p-1).divisors,W d)=∑ p∈P,if q∣p-1 then (1:ℝ) else 0 :=
      Finset.sum_congr rfl E
    rw [HE,←Finset.sum_filter]
    have H : P.filter (fun p=>q∣p-1)=prattLabelShiftedPrimeDyad q X := by
      simp only [P,prattLabelShiftedPrimeDyad,Finset.filter_filter]
    simp [H]
  change |(∑ p∈P,∑ d∈(p-1).divisors,W d)-((X:ℝ)/U)*(∑ d∈D,W d/(d.totient:ℝ))|≤
    K*((X:ℝ)*U^(-(1+a))+(X:ℝ)*U^(-a)*(∑ d∈D,|W d|/((d:ℝ)*Real.log ((X:ℝ)/d)))) at hH
  rw [hCount,hMain,mul_one_div] at hH
  refine hH.trans ((mul_le_mul_of_nonneg_left (add_le_add_left
    (mul_le_mul_of_nonneg_left hBud (by positivity)) _) hK.le).trans_eq ?_)
  have HE : U^(-a)/U=U^(-1-a) := by
    rw [show U^(-a)/U=U^(-a)/U^(1:ℝ) by rw [Real.rpow_one],←Real.rpow_sub hUp]
    congr 1
    ring
  rw [show (X:ℝ)*U^(-a)*(2/U)=2*(X:ℝ)*(U^(-a)/U) by ring,HE,
    show -(1+a)=(-1-a) by ring]
  ring

#print axioms pratt_label_fixed_shifted_prime_dyad
end
end Pratt
