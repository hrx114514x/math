import Suite.PrattResumeLabelPrimeGlobalLower
import Suite.PrattResumeLabelCenteredBaseMoment
namespace Pratt
open Filter
open scoped BigOperators Classical Topology
noncomputable section
set_option maxHeartbeats 2300000

/-- Exact original real-prime-population normalization, from the actual
uniform centered raw second-moment estimate at exponent ε. -/
theorem pratt_labels_real_scalar_transfer (H : PrattLabelsExternalH) (B ε : ℝ)
    (hB : 0≤B) (hε : 0<ε) :
    ∃ K : ℝ,0<K ∧ ∀ᶠ u : ℝ in atTop,
      ∀ (g : ℕ→ℝ) (c : ℝ), (∀ p,p.Prime→|g p|≤1) → |c|≤8 →
        (∀ t,0≤t→prattLabelCenteredActualMoment g c t≤B*(1+t)^ε) →
        (∑ p∈prattLabelExpPrimeCut u,|labelCost g p/Real.log (p:ℝ)-c|^2)/
          ((prattLabelExpPrimeCut u).card:ℝ)≤K*u^(-1+ε) := by
  let C := 2/Real.log 2+8
  have hC : 0<C := by unfold C; positivity
  have hT := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 2 (1/2)
    (by norm_num : (0:ℝ)<1/2)).eventually (eventually_lt_nhds (by norm_num : (0:ℝ)<1))
  refine ⟨6*C^2+24*B*2^ε,by positivity,?_⟩
  filter_upwards [pratt_labels_prime_count_real_lower H,hT,eventually_ge_atTop (1:ℝ)] with u hN hE hu
  intro g c hg hc hA
  let P := prattLabelExpPrimeCut u
  let Y := prattLabelCentered g c
  let w (p : ℕ) := |labelCost g p/Real.log (p:ℝ)-c|^2
  have hu₀ : 0<u := by linarith
  have hN₀ : 0<(P.card:ℝ) := (show 0<Real.exp u/(6*u) by positivity).trans_le hN
  have hP (p : ℕ) (hp : p∈P) : p.Prime := (Finset.mem_filter.mp hp).2
  have hExact (p : ℕ) (hp : p∈P) : w p=(Y p/Real.log (p:ℝ))^2 := by
    have hpR : (1:ℝ)<p := by exact_mod_cast (hP p hp).one_lt
    have hpL : 0<Real.log (p:ℝ) := Real.log_pos hpR
    have he : labelCost g p/Real.log (p:ℝ)-c=Y p/Real.log (p:ℝ) := by
      unfold Y prattLabelCentered
      field_simp [hpL.ne']
      ring
    unfold w
    rw [he,sq_abs]
  let S := P.filter (fun p : ℕ=>Real.log (p:ℝ)<u/2)
  let L := P.filter (fun p : ℕ=>¬Real.log (p:ℝ)<u/2)
  have hSplit : (∑ p∈S,w p)+(∑ p∈L,w p)=∑ p∈P,w p :=
    Finset.sum_filter_add_sum_filter_not P (fun p : ℕ=>Real.log (p:ℝ)<u/2) w
  have hTriv (p : ℕ) (hp : p∈P) : w p≤C^2 := by
    have hpR : (1:ℝ)<p := by exact_mod_cast (hP p hp).one_lt
    have hpL : 0<Real.log (p:ℝ) := Real.log_pos hpR
    have h := pratt_label_centered_actual_pointwise g c hg hc p (hP p hp)
    change |Y p|≤C*Real.log (p:ℝ) at h
    rw [hExact p hp,←sq_abs,abs_div,abs_of_nonneg hpL.le]
    exact pow_le_pow_left₀ (by positivity) ((div_le_iff₀ hpL).mpr h) 2
  have hSCard : (S.card:ℝ)≤Real.exp (u/2) := by
    have hSub : S⊆Finset.Icc 1 ⌊Real.exp (u/2)⌋₊ := by
      intro p hp
      obtain ⟨hp,hL⟩:=Finset.mem_filter.mp hp
      have hpP := hP p hp
      have hp₀ : 0<(p:ℝ) := by exact_mod_cast hpP.pos
      refine Finset.mem_Icc.mpr ⟨hpP.pos,Nat.le_floor ?_⟩
      exact (Real.exp_log hp₀).symm.trans_le (Real.exp_le_exp.mpr hL.le)
    have H := (Finset.card_le_card hSub).trans (by simp : (Finset.Icc 1 ⌊Real.exp (u/2)⌋₊).card≤⌊Real.exp (u/2)⌋₊)
    exact (Nat.cast_le.mpr H).trans (Nat.floor_le (Real.exp_pos _).le)
  have hSmall : (∑ p∈S,w p)≤C^2*Real.exp (u/2) := by
    calc
      _ ≤ ∑ _p∈S,C^2 := Finset.sum_le_sum
        (fun p hp=>hTriv p (Finset.mem_filter.mp hp).1)
      _ = (S.card:ℝ)*C^2 := by simp [nsmul_eq_mul]
      _ ≤ _ := (mul_le_mul_of_nonneg_right hSCard (sq_nonneg _)).trans_eq (mul_comm _ _)
  have hRaw : (∑ p∈P,Y p^2)≤Real.exp u*(B*(1+u)^ε) := by
    have hh := hA u hu₀.le
    change Real.exp (-u)*(∑ p∈P,Y p^2)≤_ at hh
    have H := mul_le_mul_of_nonneg_left hh (Real.exp_pos u).le
    rwa [←mul_assoc,←Real.exp_add,add_neg_cancel,Real.exp_zero,one_mul] at H
  have hBig : (∑ p∈L,w p)≤(4/u^2)*(Real.exp u*(B*(1+u)^ε)) := by
    calc
      _ ≤ ∑ p∈L, (4/u^2)*Y p^2 := by
        apply Finset.sum_le_sum
        intro p hp
        obtain ⟨hp,hl⟩:=Finset.mem_filter.mp hp
        have hL : u/2≤Real.log (p:ℝ) := le_of_not_gt hl
        have hp₀ : 0<Real.log (p:ℝ) := by linarith
        rw [hExact p hp,div_pow]
        have hD := pow_le_pow_left₀ (by positivity : 0≤u/2) hL 2
        calc
          _ ≤ Y p^2/(u/2)^2 := div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hD
          _ = _ := by ring
      _ = (4/u^2)*(∑ p∈L,Y p^2) := by rw [Finset.mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left
        ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun p _ _=>sq_nonneg _)).trans hRaw)
        (by positivity)
  have hInv : 1/(P.card:ℝ)≤(6*u)/Real.exp u :=
    (one_div_le_one_div_of_le (by positivity : 0<Real.exp u/(6*u)) hN).trans_eq (by field_simp [(Real.exp_pos u).ne',hu₀.ne'])
  have hU : u^2*Real.exp (-(u/2))≤1 := by
    change u^(2:ℝ)*Real.exp (-(1/2)*u)<1 at hE
    rw [Real.rpow_two,show -(1/2:ℝ)*u= -(u/2) by ring] at hE
    exact hE.le
  have hLoss : u*Real.exp (-(u/2))≤1/u := by
    apply (le_div_iff₀ hu₀).mpr
    calc
      _ = u^2*Real.exp (-(u/2)) := by ring
      _ ≤ _ := hU
  have hInvU : 1/u=u^(-(1:ℝ)) := by rw [one_div,Real.rpow_neg hu₀.le,Real.rpow_one]
  have hNormSmall : C^2*Real.exp (u/2)*(6*u/Real.exp u)≤6*C^2*u^(-1+ε) := by
    calc
      _ = (6*C^2)*(u*Real.exp (-(u/2))) := by
        rw [div_eq_mul_inv (6*u) (Real.exp u),←Real.exp_neg]
        calc
          _ = (6*C^2)*u*(Real.exp (u/2)*Real.exp (-u)) := by ring
          _ = _ := by rw [←Real.exp_add,show u/2+-u= -(u/2) by ring]; ring
      _ ≤ (6*C^2)*(1/u) := mul_le_mul_of_nonneg_left hLoss (by positivity)
      _ ≤ _ := by
        rw [hInvU]
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hu (by linarith)) (by positivity)
  have hNormBig : ((4/u^2)*(Real.exp u*(B*(1+u)^ε)))*(6*u/Real.exp u)≤
      24*B*2^ε*u^(-1+ε) := by
    have hh : (1+u)^ε≤2^ε*u^ε := by
      rw [←Real.mul_rpow (by norm_num : (0:ℝ)≤2) hu₀.le]
      exact Real.rpow_le_rpow (by positivity) (by linarith) hε.le
    calc
      _ = (24*B/u)*(1+u)^ε := by field_simp [hu₀.ne',(Real.exp_pos u).ne']; ring
      _ ≤ (24*B/u)*(2^ε*u^ε) := mul_le_mul_of_nonneg_left hh (by positivity)
      _ = _ := by
        rw [div_eq_mul_one_div (24*B) u,hInvU]
        calc
          _ = (24*B*2^ε)*(u^(-(1:ℝ))*u^ε) := by ring
          _ = _ := by rw [←Real.rpow_add hu₀]
  change (∑ p∈P,w p)/(P.card:ℝ)≤_
  rw [←hSplit,div_eq_mul_one_div]
  refine (mul_le_mul_of_nonneg_left hInv (add_nonneg (Finset.sum_nonneg (fun p hp=>show 0≤w p from sq_nonneg _))
    (Finset.sum_nonneg (fun p hp=>show 0≤w p from sq_nonneg _)))).trans ?_
  rw [add_mul]
  calc
    _ ≤ C^2*Real.exp (u/2)*(6*u/Real.exp u)+
        ((4/u^2)*(Real.exp u*(B*(1+u)^ε)))*(6*u/Real.exp u) :=
      add_le_add (mul_le_mul_of_nonneg_right hSmall (by positivity))
        (mul_le_mul_of_nonneg_right hBig (by positivity))
    _ ≤ _ := by
      rw [add_mul]
      exact add_le_add hNormSmall hNormBig

#print axioms pratt_labels_real_scalar_transfer
end
end Pratt
