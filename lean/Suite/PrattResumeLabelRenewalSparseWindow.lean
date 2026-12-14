import Suite.PrattResumeLabelRenewalSparseBounds
import Suite.PrattResumeLabelFirstSparseTransfer

namespace Pratt
open scoped BigOperators Classical Interval
noncomputable section
set_option maxHeartbeats 3500000

/-- The source's sharpened large-label renewal estimate throughout the
genuine polynomial log window. The final Z^-5 is stronger than the stated
Z^-3 allowance; the external Hughes input remains explicit. -/
theorem pratt_labels_renewal_sparse_window_source (H : PrattLabelsExternalH)
    (a B : ℝ) (ha : 0<a) (ha' : a<1/2) (hB : 1<B) :
    ∃ K Z₀ : ℝ,0<K ∧ 4≤Z₀ ∧
      ∀ Z u : ℝ,Z₀≤Z → Z≤u → u≤Z^B →
      ∀ g : ℕ→ℝ,(∀ q : ℕ,(q:ℝ)≤Real.exp Z → g q=0) →
      (∀ q,q.Prime→|g q|≤1) →
      |prattLabelRenewalProfile (labelCost g) u-prattLabelRenewalMean (labelCost g) u-
        prattLabelRenewalProfile g u|≤K*((Real.log Z/Z)*u^(-a)+1/Z^5) := by
  obtain ⟨C,K,Z₁,hC,hK,hZ₁,HW⟩:=pratt_label_large_sparse_window_global B hB
  obtain ⟨A,hA,HA⟩:=pratt_label_first_sparse_transfer H a ha ha'
  let L := 2/Real.log 2
  let D := prattLabelSparseCorrectionConstant
  have hL : 0<L := div_pos (by norm_num) (Real.log_pos (by norm_num))
  have hD : 0≤D := mul_nonneg (by positivity : 0≤16/Real.log 2)
    (tsum_nonneg (fun (_:ℕ)=>by positivity))
  let U₁ := (A+4*Real.log 2)*K
  let U₂ := 4*L*K+D*16^4
  have hU₁ : 0<U₁ := by unfold U₁; positivity
  have hU₂ : 0≤U₂ := by unfold U₂; positivity
  refine ⟨U₁+U₂,max 4 Z₁,by linarith,le_max_left _ _,?_⟩
  intro Z u hZ₀ hu hwin g hgz hg
  have hZ : 4≤Z := (le_max_left _ _).trans hZ₀
  have hZ' : 0<Z := by linarith
  have hUp : 0<u := by linarith
  have hU1 : 1≤u := by linarith
  have hU4 : 4≤u := hZ.trans hu
  have hZu : Z₁≤Z := (le_max_right _ _).trans hZ₀
  obtain ⟨hW,hG⟩:=HW Z u hZu hu hwin
  let E := prattLabelLargeExc C Z u
  let w := ∑ q∈E,prattLabelPrimeLogWeight q
  let ε := K*(Real.log Z/Z)
  have hε : 0<ε := mul_pos hK (div_pos (Real.log_pos (by linarith)) hZ')
  have hW' : w≤K/Z^5 := hW
  have hE : E⊆prattLabelExpPrimeCut u := Finset.filter_subset _ _
  let F := labelCost g
  let x := Real.exp u
  let N := ⌊x⌋₊
  let R := prattLabelRenewalProfile F u
  let R₀ := prattLabelRenewalProfile g u
  let J := prattLabelRenewalMean F u
  let M := prattLabelPrimeChildModel N F
  let C₀ := prattLabelRenewalCorrection F u
  have hX : 1≤x := Real.one_le_exp_iff.mpr hUp.le
  have hXL : 4≤Real.log x := (Real.log_exp u).symm ▸ hU4
  have HT := HA x hX hXL E hE F ε L hε hL.le
    (fun q hq=>labelCost_abs_log_bound g q (Finset.mem_filter.mp (hE hq)).2 hg)
    (hG g hgz hg)
  change |prattLabelRealFirstError x F|≤A*ε*x*(Real.log x)^(-a)+3*L*x*w at HT
  have HE : Real.exp (-u)*x=1 := by unfold x; rw [←Real.exp_add,neg_add_cancel,Real.exp_zero]
  have HR : |R-R₀-M/u|≤A*ε*u^(-a)+3*L*w := by
    have HM : R-R₀=Real.exp (-u)*prattLabelFirstPrefix N F := by
      unfold R R₀ prattLabelRenewalProfile prattLabelExpPrimeSum
      change Real.exp (-u)*(∑ p∈(Finset.Icc 1 N).filter Nat.Prime,labelCost g p)-
        Real.exp (-u)*(∑ p∈(Finset.Icc 1 N).filter Nat.Prime,g p)=_
      rw [pratt_label_first_prefix_label_cost]
      ring
    have HEqual : R-R₀-M/u=Real.exp (-u)*prattLabelRealFirstError x F := by
      rw [HM]
      unfold prattLabelRealFirstError
      change _=Real.exp (-u)*(prattLabelFirstPrefix N F-x/Real.log x*M)
      have hLog : Real.log x=u := Real.log_exp u
      rw [hLog,mul_sub]
      rw [show Real.exp (-u)*(x/u*M)=(Real.exp (-u)*x)*(M/u) by ring,HE,one_mul]
    rw [HEqual,abs_mul,abs_of_pos (Real.exp_pos _)]
    refine (mul_le_mul_of_nonneg_left HT (Real.exp_pos _).le).trans_eq ?_
    rw [show Real.log x=u from Real.log_exp u]
    rw [show Real.exp (-u)*(A*ε*x*u^(-a)+3*L*x*w)=
      (Real.exp (-u)*x)*(A*ε*u^(-a)+3*L*w) by ring,HE,one_mul]
  have Hprof : |R|≤4*ε*Real.log 2+L*w :=
    pratt_label_large_profile_from_window C Z u ε hε.le g hg (hG g hgz hg)
  have Hcorr : |C₀|≤D*Real.exp (-Z/4) := pratt_label_renewal_correction_sparse Z u hZ' g hg hgz
  have hPow : 1/u≤u^(-a) := by
    rw [one_div,←Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hU1 (by linarith)
  have HD : Real.exp (-Z/4)≤16^4/Z^4 := by
    have H : Z/16≤Real.exp (Z/16) := by linarith [Real.add_one_le_exp (Z/16)]
    have HH := pow_le_pow_left₀ (show 0≤Z/16 by positivity) H 4
    rw [←Real.exp_nat_mul,Nat.cast_ofNat,show (4:ℝ)*(Z/16)=Z/4 by ring] at HH
    rw [show -Z/4=-(Z/4) by ring,Real.exp_neg,←one_div]
    apply (div_le_div_iff₀ (Real.exp_pos _) (by positivity : 0<Z^4)).mpr
    have HEq : (Z/16)^4=(Z^4)/(16^4) := by ring
    rw [HEq] at HH
    simpa only [mul_comm,mul_one] using (div_le_iff₀ (by norm_num : (0:ℝ)<16^4)).mp HH
  have hCorrU : |C₀|/u≤(D*16^4)/Z^5 := by
    refine (div_le_div_of_nonneg_right ((Hcorr.trans
      (mul_le_mul_of_nonneg_left HD hD))) hUp.le).trans ?_
    exact (div_le_div_of_nonneg_left (by positivity) hZ' hu).trans_eq (by field_simp [hZ'.ne'] <;> ring_nf <;> simp)
  have hProfU : |R|/u≤(4*ε*Real.log 2)*u^(-a)+L*(K/Z^5) := by
    refine (div_le_div_of_nonneg_right Hprof hUp.le).trans ?_
    rw [add_div,div_eq_mul_one_div]
    exact add_le_add (mul_le_mul_of_nonneg_left hPow (by positivity))
      ((div_le_self (mul_nonneg hL.le (Finset.sum_nonneg (fun q hq=>
        pratt_label_prime_log_weight_nonneg q (Finset.mem_filter.mp (hE hq)).2))) hU1).trans
        (mul_le_mul_of_nonneg_left hW' hL.le))
  have HJ : M/u=J+(R+C₀)/u := by
    unfold M J prattLabelRenewalMean R C₀
    rw [pratt_label_renewal_partial_source F u hUp.le]
    ring
  change |R-J-R₀|≤(U₁+U₂)*_
  rw [show R-J-R₀=(R-R₀-M/u)+((R+C₀)/u) by linarith only [HJ] ]
  refine (abs_add_le _ _).trans ?_
  rw [abs_div,abs_of_pos hUp]
  refine (add_le_add HR (div_le_div_of_nonneg_right (abs_add_le _ _) hUp.le)).trans ?_
  rw [add_div]
  calc
    _ ≤ A*ε*u^(-a)+3*L*(K/Z^5)+
      (((4*ε*Real.log 2)*u^(-a)+L*(K/Z^5))+(D*16^4)/Z^5) :=
      add_le_add (add_le_add_left (mul_le_mul_of_nonneg_left hW' (by positivity)) _)
        (add_le_add hProfU hCorrU)
    _ = U₁*((Real.log Z/Z)*u^(-a))+U₂*(1/Z^5) := by unfold U₁ U₂ ε; ring
    _ ≤ (U₁+U₂)*((Real.log Z/Z)*u^(-a))+(U₁+U₂)*(1/Z^5) :=
      add_le_add (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hU₂) (mul_nonneg (div_nonneg (Real.log_nonneg (by linarith)) hZ'.le) (Real.rpow_nonneg hUp.le _))) (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hU₁.le) (by positivity))
    _ = _ := by ring

#print axioms pratt_labels_renewal_sparse_window_source
end
end Pratt
