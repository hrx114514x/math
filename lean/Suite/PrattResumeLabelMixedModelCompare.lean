import Suite.PrattResumeLabelMixedModelExtend
namespace Pratt
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 2400000

def prattLabelComplexFullModel (u : ℝ) (F G : ℕ→ℂ) : ℂ :=
  prattLabelComplexDiagonalModel ⌊Real.exp u⌋₊ F G+
    prattLabelComplexOffDiagonalModel ⌊Real.exp u⌋₊ F G

theorem pratt_label_mixed_model_full_at_cut (X : ℕ) (a : ℝ) (F G : ℕ→ℂ)
    (hN : prattLabelInteriorNatCut X=⌊Real.exp a⌋₊) :
    prattLabelMixedDyadModel X F G=prattLabelComplexFullModel a F G := by
  rw [pratt_label_complex_mixed_model_exact,hN]
  rfl

theorem pratt_label_complex_full_model_compare (B : ℝ) (hB : 0<B) :
    ∃ K : ℝ,0<K ∧ ∀ a U u : ℝ, 1≤u→0≤a→a≤U→u/2≤U→U≤u→u-a≤2*Real.sqrt u →
      ∀ F G : ℕ→ℂ,(∀ q,q.Prime→‖F q‖≤B*Real.log (q:ℝ)) →
        (∀ q,q.Prime→‖G q‖≤B*Real.log (q:ℝ)) →
        ‖prattLabelComplexFullModel u F G/(u:ℂ)‖≤K*u ∧
        ‖prattLabelComplexFullModel a F G/(U:ℂ)-prattLabelComplexFullModel u F G/(u:ℂ)‖≤K*Real.sqrt u := by
  obtain ⟨K,hK,HK⟩:=pratt_label_complex_models_extend B hB
  refine ⟨56*K,by positivity,?_⟩
  intro a U u hu ha haU hU₁ hU₂ hGap F G hF hG
  let M (v : ℝ) := prattLabelComplexFullModel v F G
  let s := Real.sqrt u
  have hu₀ : 0<u := by linarith
  have hU₀ : 0<U := by linarith
  have hS : 1≤s := by unfold s; exact Real.one_le_sqrt.mpr hu
  have hZ : M 0=0 := by
    unfold M prattLabelComplexFullModel
    rw [Real.exp_zero,Nat.floor_one]
    unfold prattLabelComplexDiagonalModel prattLabelComplexOffDiagonalModel prattLabelPrimePairCut
    have hE : (Finset.Icc 1 1).filter Nat.Prime=∅ := by
      apply Finset.not_nonempty_iff_eq_empty.mp
      rintro ⟨q,hq⟩
      have hQ := (Finset.mem_filter.mp hq).2.two_le
      have h₁ := (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).2
      omega
    rw [hE]
    simp
  have hΔ (v : ℝ) (hv : 0≤v) (hvU : v≤u) :
      ‖M u-M v‖≤2*K*(1+u)*(1+u-v) := by
    obtain ⟨hD,hO⟩:=HK v u hv hvU F G hF hG
    unfold M prattLabelComplexFullModel
    have hh : ∀ a b c d : ℂ, a+b-(c+d)=(a-c)+(b-d) := by intro a b c d; ring
    rw [hh]
    exact (norm_add_le _ _).trans ((add_le_add hD hO).trans_eq (by ring))
  have hFull : ‖M u‖≤8*K*u^2 := by
    have q := hΔ 0 le_rfl hu₀.le
    rw [hZ,sub_zero,sub_zero] at q
    refine q.trans ?_
    have h1 : 1+u≤2*u := by linarith
    have h2 := mul_le_mul h1 h1 (by positivity : 0≤1+u) (by positivity : 0≤2*u)
    nlinarith only [mul_le_mul_of_nonneg_left h2 (show 0≤2*K by positivity)]
  have hCut : ‖M a-M u‖≤12*K*u*s := by
    rw [norm_sub_rev]
    have h := hΔ a ha (haU.trans hU₂)
    have h1 : 1+u≤2*u := by linarith
    have h2 : 1+u-a≤3*s := by linarith
    refine h.trans ?_
    have H := mul_le_mul h1 h2 (show 0≤1+u-a by linarith) (show 0≤2*u by positivity)
    nlinarith only [mul_le_mul_of_nonneg_left H (show 0≤2*K by positivity)]
  constructor
  · change ‖M u/(u:ℂ)‖≤_
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hu₀.le]
    refine (div_le_div_of_nonneg_right hFull hu₀.le).trans ?_
    rw [show 8*K*u^2/u=8*K*u by field_simp [hu₀.ne']; ring]
    nlinarith only [mul_nonneg hK.le hu₀.le]
  · change ‖M a/(U:ℂ)-M u/(u:ℂ)‖≤_
    have he : M a/(U:ℂ)-M u/(u:ℂ)=
        (M a-M u)/(U:ℂ)+M u*Complex.ofReal ((u-U)/(u*U)) := by
      push_cast
      field_simp [Complex.ofReal_ne_zero.mpr hu₀.ne',Complex.ofReal_ne_zero.mpr hU₀.ne']
      ring
    rw [he]
    refine (norm_add_le _ _).trans ?_
    rw [norm_div,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
      abs_of_nonneg hU₀.le,abs_of_nonneg (div_nonneg (by linarith : 0≤u-U) (by positivity))]
    have hg : u-U≤2*s := by linarith
    have hI : 1/U≤2/u := by
      have H := one_div_le_one_div_of_le (show 0<u/2 by positivity) hU₁
      refine H.trans_eq ?_
      field_simp [hu₀.ne']
    have hA₁ : ‖M a-M u‖/U≤24*K*s := by
      rw [div_eq_mul_one_div]
      refine (mul_le_mul hCut hI (by positivity) (by positivity)).trans_eq ?_
      field_simp [hu₀.ne']
      ring
    have hA₂ : ‖M u‖*((u-U)/(u*U))≤32*K*s := by
      have H : (u-U)/(u*U)≤(2*s/u)*(2/u) := by
        rw [show (u-U)/(u*U)=((u-U)/u)*(1/U) by ring]
        exact mul_le_mul (div_le_div_of_nonneg_right hg hu₀.le) hI (by positivity) (by positivity)
      refine (mul_le_mul hFull H (div_nonneg (by linarith) (by positivity)) (by positivity)).trans_eq ?_
      field_simp [hu₀.ne']
      ring
    exact (add_le_add hA₁ hA₂).trans_eq (by unfold s; ring)

#print axioms pratt_label_complex_full_model_compare
end
end Pratt
