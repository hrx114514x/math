import Suite.PrattResumeLabelFirstExceptionWeight

namespace Pratt
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 2600000

theorem pratt_label_first_exceptional_model (N : ℕ) (E : Finset ℕ) (f : ℕ→ℝ) (C : ℝ)
    (hE : E⊆(Finset.Icc 1 N).filter Nat.Prime)
    (hf : ∀ q∈E,|f q|≤C*Real.log (q:ℝ)) :
    |prattLabelPrimeChildModel N (fun q=>if q∈E then f q else 0)|≤
      2*C*(∑ q∈E,prattLabelPrimeLogWeight q) := by
  let P := (Finset.Icc 1 N).filter Nat.Prime
  unfold prattLabelPrimeChildModel
  have HE : (∑ q∈P,(if q∈E then f q else 0)/((q:ℝ)-1))=∑ q∈E,f q/((q:ℝ)-1) := by
    rw [←Finset.sum_subset hE (f:=fun q=>(if q∈E then f q else 0)/((q:ℝ)-1))]
    · exact Finset.sum_congr rfl (fun q hq=>by rw [if_pos hq])
    · intro q _ hq
      rw [if_neg hq,zero_div]
  change |∑ q∈P,(if q∈E then f q else 0)/((q:ℝ)-1)|≤_
  rw [HE,Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun q hq=>?_))
  have hP : q.Prime := (Finset.mem_filter.mp (hE hq)).2
  have HQ : (2:ℝ)≤q := by exact_mod_cast hP.two_le
  have hq₀ : (0:ℝ)<q := by linarith
  have hq₁ : (0:ℝ)<(q:ℝ)-1 := by linarith
  have HC : 0≤C*Real.log (q:ℝ) := (abs_nonneg _).trans (hf q hq)
  rw [abs_div,abs_of_pos hq₁]
  refine (div_le_div_of_nonneg_right (hf q hq) hq₁.le).trans ?_
  unfold prattLabelPrimeLogWeight
  rw [show 2*C*(Real.log (q:ℝ)/(q:ℝ))=2*(C*Real.log (q:ℝ))/(q:ℝ) by ring]
  apply (div_le_div_iff₀ hq₁ hq₀).mpr
  nlinarith only [mul_nonneg HC (show 0≤(q:ℝ)-2 by linarith)]

def prattLabelRealFirstError (x : ℝ) (f : ℕ→ℝ) : ℝ :=
  prattLabelFirstPrefix ⌊x⌋₊ f-(x/Real.log x)*prattLabelPrimeChildModel ⌊x⌋₊ f

theorem pratt_label_first_error_scale (x B : ℝ) (f : ℕ→ℝ) :
    prattLabelRealFirstError x (fun q=>f q/B)=prattLabelRealFirstError x f/B := by
  unfold prattLabelRealFirstError prattLabelFirstPrefix prattLabelPrimeChildModel
  simp_rw [show ∀ (d e : ℝ),d/B/e=d/e/B from fun d e=>by ring,←Finset.sum_div]
  ring

theorem pratt_label_first_error_split (x : ℝ) (E : Finset ℕ)
    (hE : E⊆(Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime) (f : ℕ→ℝ) :
    let P := (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime
    prattLabelRealFirstError x f =
      prattLabelRealFirstError x (fun q=>if q∈P ∧ q∉E then f q else 0)+
      prattLabelRealFirstError x (fun q=>if q∈E then f q else 0) := by
  dsimp only
  let N := ⌊x⌋₊
  let P := (Finset.Icc 1 N).filter Nat.Prime
  let U (q : ℕ) := if q∈P ∧ q∉E then f q else 0
  let V (q : ℕ) := if q∈E then f q else 0
  have hId (q : ℕ) (hq : q∈P) : f q=U q+V q := by
    by_cases H : q∈E <;> simp [U,V,H,hq]
  have hM : prattLabelPrimeChildModel N f=prattLabelPrimeChildModel N U+prattLabelPrimeChildModel N V := by
    unfold prattLabelPrimeChildModel
    rw [←Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun q hq=>by rw [hId q hq,add_div])
  have hT : prattLabelFirstPrefix N f=prattLabelFirstPrefix N U+prattLabelFirstPrefix N V := by
    unfold prattLabelFirstPrefix
    rw [←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro p hp
    rw [←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro q hq
    have hqp := (Finset.mem_filter.mp hq).2
    have hqd := (Nat.mem_divisors.mp (Finset.mem_filter.mp hq).1)
    have hqN := (Nat.le_of_dvd (Nat.pos_of_ne_zero hqd.2) hqd.1).trans
      ((Nat.sub_le _ _).trans (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2)
    exact hId q (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hqp.pos,hqN⟩,hqp⟩)
  change prattLabelRealFirstError x f=prattLabelRealFirstError x U+prattLabelRealFirstError x V
  unfold prattLabelRealFirstError
  change prattLabelFirstPrefix N f-(x/Real.log x)*prattLabelPrimeChildModel N f=_
  rw [hM,hT]
  ring

/-- Uniform first moment under actual exceptional coefficient deletion;
the divisor sampling and the model both keep the sharp bad mass budget. -/
theorem pratt_label_first_sparse_transfer (H : PrattLabelsExternalH) (a : ℝ) (ha : 0<a) (ha' : a<1/2) :
    ∃ K : ℝ,0<K ∧ ∀ x : ℝ,1≤x→4≤Real.log x→ ∀ E : Finset ℕ,
      E⊆(Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime →
      ∀ f : ℕ→ℝ,∀ ε C : ℝ,0<ε → 0≤C →
      (∀ q∈E,|f q|≤C*Real.log (q:ℝ)) →
      (∀ q∈(Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime,q∉E → |f q|≤ε*Real.log (q:ℝ)) →
      |prattLabelRealFirstError x f|≤K*ε*x*(Real.log x)^(-a)+
        3*C*x*(∑ q∈E,prattLabelPrimeLogWeight q) := by
  obtain ⟨K,hK,HK⟩:=pratt_labels_first_moment_source H a ha ha'
  refine ⟨K,hK,?_⟩
  intro x hx hxL E hE f ε C hε hC hfB hfG
  let N := ⌊x⌋₊
  let P := (Finset.Icc 1 N).filter Nat.Prime
  let U (q : ℕ) := if q∈P ∧ q∉E then f q else 0
  let V (q : ℕ) := if q∈E then f q else 0
  let w := ∑ q∈E,prattLabelPrimeLogWeight q
  have hw : 0≤w := Finset.sum_nonneg (fun q hq=>pratt_label_prime_log_weight_nonneg q
    (Finset.mem_filter.mp (hE hq)).2)
  have hX : 0<x := by linarith
  have hXL : 0<Real.log x := by linarith
  have hU (q : ℕ) (hq : q.Prime) : |U q/ε|≤Real.log (q:ℝ) := by
    unfold U
    rw [abs_div,abs_of_pos hε]
    by_cases H : q∈P ∧ q∉E
    · rw [if_pos H]
      exact (div_le_iff₀ hε).mpr ((hfG q H.1 H.2).trans_eq (mul_comm _ _))
    · rw [if_neg H,abs_zero,zero_div]
      exact Real.log_nonneg (by exact_mod_cast hq.one_lt.le)
  have HG := HK x hx hxL (fun q=>U q/ε) hU
  change |prattLabelRealFirstError x (fun q=>U q/ε)|≤K*x*(Real.log x)^(-a) at HG
  rw [pratt_label_first_error_scale,abs_div,abs_of_pos hε] at HG
  have HG' : |prattLabelRealFirstError x U|≤K*ε*x*(Real.log x)^(-a) :=
    ((div_le_iff₀ hε).mp HG).trans_eq (by ring)
  have HT : |prattLabelFirstPrefix N V|≤C*(N:ℝ)*w :=
    pratt_label_first_exceptional_weight N E f C hC (fun q hq=>(Finset.mem_filter.mp (hE hq)).2) hfB
  have HM : |prattLabelPrimeChildModel N V|≤2*C*w :=
    pratt_label_first_exceptional_model N E f C hE hfB
  have hN : (N:ℝ)≤x := Nat.floor_le hX.le
  have hDiv : x/Real.log x≤x := div_le_self hX.le (by linarith)
  have HB : |prattLabelRealFirstError x V|≤3*C*x*w := by
    change |prattLabelFirstPrefix N V-(x/Real.log x)*prattLabelPrimeChildModel N V|≤_
    refine (abs_sub _ _).trans ?_
    rw [abs_mul,abs_of_nonneg (by positivity : 0≤x/Real.log x)]
    refine (add_le_add HT (mul_le_mul_of_nonneg_left HM (by positivity))).trans ?_
    have HA := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hN hC) hw
    have HC := mul_le_mul_of_nonneg_right hDiv (show 0≤2*C*w by positivity)
    exact (add_le_add HA HC).trans_eq (by ring)
  rw [pratt_label_first_error_split x E hE f]
  exact (abs_add_le _ _).trans (add_le_add HG' HB)

#print axioms pratt_label_first_sparse_transfer
end
end Pratt
