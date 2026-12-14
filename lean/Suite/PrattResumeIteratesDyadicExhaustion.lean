import Suite.PrattResumeIteratesOriginalRealEulerTypical

namespace Pratt
open Set Filter
open scoped Topology BigOperators Classical
noncomputable section

def prattActualFullPrefix (primeOnly : Bool) (N : ℕ) : Finset ℕ :=
  (Finset.Icc 1 N).filter (fun n=>primeOnly=true→n.Prime)

def prattActualHalfDyad (primeOnly : Bool) (N : ℕ) : Finset ℕ :=
  prattActualFullPrefix primeOnly N \ prattActualFullPrefix primeOnly (N/2)

theorem pratt_actual_full_prefix_mono (primeOnly : Bool) : Monotone (prattActualFullPrefix primeOnly) := by
  intro a b hab
  exact Finset.filter_subset_filter _ (Finset.Icc_subset_Icc_right hab)

theorem pratt_actual_half_dyad_exact (primeOnly : Bool) (N : ℕ) :
    prattActualHalfDyad primeOnly N=
      (Finset.Ioc (N/2) N).filter (fun n=>primeOnly=true→n.Prime) := by
  ext n
  simp only [prattActualHalfDyad,prattActualFullPrefix,Finset.mem_sdiff,Finset.mem_filter,Finset.mem_Icc,Finset.mem_Ioc]
  constructor
  · rintro ⟨⟨⟨n1,nN⟩,nP⟩,notH⟩
    have F : ¬n≤N/2 := fun h=>notH ⟨⟨n1,h⟩,nP⟩
    exact ⟨⟨by omega,nN⟩,nP⟩
  · rintro ⟨⟨hn,nN⟩,nP⟩
    exact ⟨⟨⟨by omega,nN⟩,nP⟩,fun H=>not_le_of_gt hn H.1.2⟩

theorem pratt_actual_full_inverse_card_tendsto (primeOnly : Bool) :
    Tendsto (fun N : ℕ=>((prattActualFullPrefix primeOnly N).card:ℝ)⁻¹) atTop (𝓝 0) := by
  have Half : Tendsto (fun N : ℕ=>N/2) atTop atTop := by
    apply tendsto_atTop_atTop.mpr
    intro a
    exact ⟨2*a,fun N hN=>by omega⟩
  have H := (pratt_early_input_dyad_inverse_card_tendsto primeOnly).comp Half
  have P := Half.eventually (pratt_dyad_input_eventually_positive primeOnly)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds H
    (Eventually.of_forall (fun _=>by positivity))
  filter_upwards [P] with N hP
  let M := N/2
  have S : prattLateInputDyad primeOnly M⊆prattActualFullPrefix primeOnly N := by
    intro n hn
    obtain ⟨hn,pp⟩ := Finset.mem_filter.mp hn
    obtain ⟨a,b⟩ := Finset.mem_Ioc.mp hn
    have L : 2*M≤N := by dsimp [M]; omega
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,b.trans L⟩,pp⟩
  have P : 0<((prattLateInputDyad primeOnly M).card:ℝ) := by exact_mod_cast hP
  have N' : ((prattLateInputDyad primeOnly M).card:ℝ)≤
      ((prattActualFullPrefix primeOnly N).card:ℝ) := by exact_mod_cast Finset.card_le_card S
  simpa only [one_div] using one_div_le_one_div_of_le P N'

/-- Direct dyadic exhaustion for an actual, x-independent bad
predicate. Each large dyad's bad count is compared with its own true
population, so no PNT upper bound on small prefixes is needed. -/
theorem pratt_actual_full_prefix_from_dyads (primeOnly : Bool) (bad : ℕ→Prop) [DecidablePred bad]
    (hDyad : ∀ ε : ℝ,0<ε→∀ᶠ N : ℕ in atTop,
      (((prattActualHalfDyad primeOnly N).filter bad).card:ℝ)≤
        ε*((prattActualHalfDyad primeOnly N).card:ℝ)) :
    Tendsto (fun N : ℕ=>(((prattActualFullPrefix primeOnly N).filter bad).card:ℝ)/
      ((prattActualFullPrefix primeOnly N).card:ℝ)) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr ?_
  intro ε he
  have e0 : 0<ε/2 := by positivity
  let S := prattActualFullPrefix primeOnly
  let A (N : ℕ) := (S N).filter bad
  obtain ⟨K,hK⟩ := eventually_atTop.mp (hDyad (ε/2) e0)
  let C := max 1 K
  have hNat : ∀ N : ℕ, (A N).card≤N := by
    intro N
    have S1 : S N⊆Finset.Icc 1 N := Finset.filter_subset _ _
    exact ((Finset.card_filter_le _ _).trans (Finset.card_le_card S1)).trans_eq
      (by simp [Nat.card_Icc])
  have hMon (N : ℕ) : S (N/2)⊆S N :=
    pratt_actual_full_prefix_mono primeOnly (Nat.div_le_self _ _)
  have G (N : ℕ) : ((A N).card:ℝ)≤(ε/2)*((S N).card:ℝ)+(C:ℝ) := by
    induction N using Nat.strong_induction_on with
    | h N ih =>
      by_cases H : N<C
      · have E : ((A N).card:ℝ)≤(C:ℝ) := by exact_mod_cast (hNat N).trans H.le
        have F : 0≤(ε/2)*((S N).card:ℝ) := by positivity
        linarith only [E,F]
      · have H' : C≤N := le_of_not_gt H
        have hPos : 0<N := lt_of_lt_of_le Nat.zero_lt_one ((le_max_left _ _).trans H')
        have hLT : N/2<N := Nat.div_lt_self hPos (by decide)
        have L := ih (N/2) hLT
        have B := hK N ((le_max_right _ _).trans H')
        have sa : A (N/2)⊆A N := Finset.filter_subset_filter _ (hMon N)
        have BS : (prattActualHalfDyad primeOnly N).filter bad=A N\A (N/2) := by
          ext q
          simp only [prattActualHalfDyad,A,S,Finset.mem_sdiff,Finset.mem_filter]
          tauto
        have E1 : ((A N\A (N/2)).card:ℝ)+((A (N/2)).card:ℝ)=((A N).card:ℝ) := by
          exact_mod_cast Finset.card_sdiff_add_card_eq_card sa
        have E2 : ((prattActualHalfDyad primeOnly N).card:ℝ)+((S (N/2)).card:ℝ)=((S N).card:ℝ) := by
          exact_mod_cast Finset.card_sdiff_add_card_eq_card (hMon N)
        rw [BS] at B
        rw [←E1,←E2,mul_add]
        linarith only [L,B]
  have Z := (pratt_actual_full_inverse_card_tendsto primeOnly).const_mul (C:ℝ)
  rw [mul_zero] at Z
  have W := Z.eventually (eventually_lt_nhds e0)
  filter_upwards [W] with N hW
  let d := ((S N).card:ℝ)
  have d0 : 0≤d := by positivity
  change dist (((A N).card:ℝ)/d) 0<ε
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (by positivity)]
  by_cases h : d=0
  · rw [h,div_zero]
    exact he
  have dP := lt_of_le_of_ne d0 (Ne.symm h)
  have U := div_le_div_of_nonneg_right (G N) d0
  change ((A N).card:ℝ)/d≤((ε/2)*d+(C:ℝ))/d at U
  rw [add_div,mul_div_assoc,div_self dP.ne',mul_one] at U
  change (C:ℝ)*d⁻¹<ε/2 at hW
  have V : (C:ℝ)/d<ε/2 := by simpa only [div_eq_mul_inv] using hW
  exact U.trans_lt (by linarith only [V])

#print axioms pratt_actual_full_inverse_card_tendsto
#print axioms pratt_actual_full_prefix_from_dyads
end
end Pratt
