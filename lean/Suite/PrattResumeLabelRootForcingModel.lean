import Suite.PrattResumeLabelRootIntegralFinite

namespace Pratt
open MeasureTheory Set
open scoped BigOperators Classical Interval
noncomputable section
set_option maxHeartbeats 3500000

/-- Replacement of the exact finite-window root forcing by the full
signed root model, with explicit bounds on both cutoff and kernel errors. -/
theorem pratt_label_root_forcing_model (Z V : ℝ) (hZ : 2≤Z) (hZV : Z≤V)
    (g : ℕ→ℝ) (hgz : ∀ q : ℕ,(q:ℝ)≤Real.exp Z→g q=0)
    (hg : ∀ q,q.Prime→|g q|≤1) :
    Summable (fun q=>g q*prattLabelRootModel q) ∧
      |(∫ t in Z..V,prattLabelRenewalProfile g t/t)-(∑' q,g q*prattLabelRootModel q)|≤
        (10+4*(3+2*prattLabelMertensError))*(1/Z^2+1/V) := by
  let P := prattLabelExpPrimeCut V
  let F := prattLabelRootWindow Z V
  let K := 4*(3+2*prattLabelMertensError)
  have hK : 0≤K := by unfold K; linarith [pratt_label_mertens_error_nonneg]
  have hZp : 0<Z := by linarith
  have hVp : 0<V := hZp.trans_le hZV
  have hDom (q : ℕ) : |g q*prattLabelRootModel q|≤prattLabelRootModel q := by
    by_cases hq : q.Prime
    · rw [abs_mul,abs_of_nonneg (pratt_label_root_model_nonneg q)]
      exact mul_le_of_le_one_left (pratt_label_root_model_nonneg q) (hg q hq)
    · rw [prattLabelRootModel,if_neg hq,mul_zero,abs_zero]
  have hAbs : Summable (fun q=>|g q*prattLabelRootModel q|) :=
    Summable.of_nonneg_of_le (fun _=>abs_nonneg _) hDom pratt_label_root_model_summable
  refine ⟨hAbs.of_abs,?_⟩
  let M := ∑ q∈F,g q*prattLabelRootModel q
  let S := ∑' q,g q*prattLabelRootModel q
  let X := ∫ t in Z..V,prattLabelRenewalProfile g t/t
  have hF (q : ℕ) (hq : q∈F) : q.Prime ∧ Z<Real.log (q:ℝ) ∧ Real.log (q:ℝ)≤V := by
    obtain ⟨hP,H⟩:=Finset.mem_filter.mp hq
    obtain ⟨hI,hqP⟩:=Finset.mem_filter.mp hP
    have hp₀ : (0:ℝ)<q := by exact_mod_cast hqP.pos
    have hV := (Nat.le_floor_iff (Real.exp_pos _).le).mp (Finset.mem_Icc.mp hI).2
    exact ⟨hqP,H,by simpa only [Real.log_exp] using Real.log_le_log hp₀ hV⟩
  have hQF (q : ℕ) (hq : q.Prime) (hM : q∉F) :
      Real.log (q:ℝ)≤Z ∨ V<Real.log (q:ℝ) := by
    by_cases H : Z<Real.log (q:ℝ)
    · right
      apply lt_of_not_ge
      intro HV
      have Hq : (q:ℝ)≤Real.exp V :=
        (Real.exp_log (show (0:ℝ)<q by exact_mod_cast hq.pos)).symm.le.trans (Real.exp_le_exp.mpr HV)
      exact hM (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
        ⟨hq.pos,Nat.le_floor Hq⟩,hq⟩,H⟩)
    · exact Or.inl (le_of_not_gt H)
  have hTail : |S-M|≤K/V := by
    let d (q : ℕ) := if q∈F then (0:ℝ) else g q*prattLabelRootModel q
    have hd : Summable (fun q=>|d q|) :=
      Summable.of_nonneg_of_le (fun _=>abs_nonneg _) (fun q=>by
        unfold d; split
        · rw [abs_zero]; exact pratt_label_root_model_nonneg q
        · exact hDom q) pratt_label_root_model_summable
    have HE : S-M=∑' q,d q := by
      let m (q : ℕ) : ℝ := if q∈F then g q*prattLabelRootModel q else 0
      have HM₀ (q : ℕ) (hq : q∉F) : m q=0 := if_neg hq
      have HMsum : Summable m := summable_of_ne_finset_zero HM₀
      have EM : (∑' q,m q)=M := (tsum_eq_sum HM₀).trans
        (Finset.sum_congr rfl (fun q hq=>if_pos hq))
      have ED (q : ℕ) : m q+d q=g q*prattLabelRootModel q := by
        by_cases h : q∈F <;> simp [m,d,h]
      have HE' := HMsum.tsum_add hd.of_abs
      simp only [ED,EM] at HE'
      change S=M+(∑' q,d q) at HE'
      linarith only [HE']
    rw [HE]
    have HT (T : Finset ℕ) : (∑ q∈T,|d q|)≤K/V := by
      let R := T.filter (fun q : ℕ=>q.Prime ∧ V<Real.log (q:ℝ))
      have hCut (q : ℕ) (hq : q∉R) (hqT : q∈T) : d q=0 := by
        by_cases h : q∈F
        · exact if_pos h
        · rw [show d q=g q*prattLabelRootModel q from if_neg h]
          by_cases hP : q.Prime
          · have HL : Real.log (q:ℝ)≤Z := (hQF q hP h).resolve_right
              (fun HH=>hq (Finset.mem_filter.mpr ⟨hqT,hP,HH⟩))
            have hq₀ : (0:ℝ)<q := by exact_mod_cast hP.pos
            rw [hgz q ((Real.exp_log hq₀).symm.le.trans (Real.exp_le_exp.mpr HL)),zero_mul]
          · rw [prattLabelRootModel,if_neg hP,mul_zero]
      have HR : (∑ q∈T,|d q|)=∑ q∈R,|d q| := by
        symm
        apply Finset.sum_subset (Finset.filter_subset _ _)
        intro q hq hR
        rw [hCut q hR hq,abs_zero]
      rw [HR]
      refine (Finset.sum_le_sum (g:=prattLabelRootModel) (fun q hq=>?_)).trans ?_
      · unfold d
        split
        · rw [abs_zero]; exact pratt_label_root_model_nonneg q
        · exact hDom q
      · exact pratt_label_root_model_tail_finite R V (hZ.trans hZV) (fun q hq=>(Finset.mem_filter.mp hq).2)
    have Hnorm : |∑' q,d q|≤∑' q,|d q| := by
      simpa only [Real.norm_eq_abs] using (norm_tsum_le_tsum_norm
        (f:=d) (by simpa only [Real.norm_eq_abs] using hd))
    exact Hnorm.trans (hd.tsum_le_of_sum_range_le (fun n=>HT (Finset.range n)))
  have hNear : |X-M|≤(10+K)/Z^2 := by
    let A (q : ℕ) := ∫ t in Real.log (q:ℝ)..V,Real.exp (-t)/t
    have HE : X=∑ q∈F,g q*A q := pratt_label_root_integral_finite Z V hZp hZV g hgz
    rw [HE]
    unfold M
    rw [←Finset.sum_sub_distrib]
    have hOne (q : ℕ) (hq : q∈F) :
        |g q*A q-g q*prattLabelRootModel q|≤Real.exp (-V)/Z+prattLabelRootModel q/Z := by
      obtain ⟨hp,hℓ,hV⟩:=hF q hq
      let ℓ := Real.log (q:ℝ)
      have hℓ₀ := hZp.trans hℓ
      have hq₀ : (0:ℝ)<q := by exact_mod_cast hp.pos
      have eQ : Real.exp (-ℓ)=1/(q:ℝ) := by unfold ℓ; rw [Real.exp_neg,Real.exp_log hq₀,one_div]
      have H₀ := pratt_label_root_integral_compare ℓ V hℓ₀ hV
      change 0≤Real.exp (-ℓ)/ℓ-A q ∧ _ at H₀
      have hE : prattLabelRootModel q=Real.exp (-ℓ)/ℓ := by
        unfold prattLabelRootModel
        rw [if_pos hp,eQ,div_div]
      have hB : |A q-prattLabelRootModel q|≤Real.exp (-V)/ℓ+prattLabelRootModel q/ℓ := by
        rw [abs_sub_comm,hE,abs_of_nonneg H₀.1]
        exact H₀.2.trans_eq (by ring)
      rw [←mul_sub,abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (hg q hp)).trans
        (hB.trans (add_le_add (div_le_div_of_nonneg_left (Real.exp_pos _).le hZp hℓ.le)
          (div_le_div_of_nonneg_left (pratt_label_root_model_nonneg q) hZp hℓ.le)))
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hOne).trans ?_)
    rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,←Finset.sum_div]
    have hCard : (F.card:ℝ)*Real.exp (-V)≤10/V := by
      have HC : (F.card:ℝ)≤P.card := Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset _ _))
      have H := pratt_label_renewal_root_bound (fun _=>1) (by intros; norm_num) V hVp
      change |Real.exp (-V)*(∑ _q∈P,(1:ℝ))|≤_ at H
      rw [abs_of_nonneg (by positivity)] at H
      simp only [Finset.sum_const,nsmul_eq_mul,mul_one] at H
      simpa only [mul_comm] using (mul_le_mul_of_nonneg_left HC (Real.exp_pos _).le).trans H
    have hMod := pratt_label_root_model_tail_finite F Z hZ (fun q hq=>⟨(hF q hq).1,(hF q hq).2.1⟩)
    have H10 : (F.card:ℝ)*(Real.exp (-V)/Z)≤10/Z^2 := by
      rw [show (F.card:ℝ)*(Real.exp (-V)/Z)=(F.card:ℝ)*Real.exp (-V)/Z by ring]
      calc
        _ ≤ (10/V)/Z := div_le_div_of_nonneg_right hCard hZp.le
        _ ≤ (10/Z)/Z := div_le_div_of_nonneg_right
          (div_le_div_of_nonneg_left (by norm_num) hZp hZV) hZp.le
        _ = _ := by rw [div_div,pow_two]
    exact (add_le_add H10 (div_le_div_of_nonneg_right hMod hZp.le)).trans_eq (by unfold K; ring)
  change |X-S|≤(10+K)*(1/Z^2+1/V)
  rw [show X-S=(X-M)+(M-S) by ring]
  have hTail' : |M-S|≤K/V := by rwa [abs_sub_comm]
  refine (abs_add_le _ _).trans ((add_le_add hNear hTail').trans ?_)
  linarith only [show 0≤(10:ℝ)/V by positivity,
    show (10+K)/Z^2+K/V+(10:ℝ)/V=(10+K)*(1/Z^2+1/V) by ring]

#print axioms pratt_label_root_forcing_model
end
end Pratt
