import Suite.PrattResumeBinaryLawCoupling
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Analysis.SpecificLimits.Basic
namespace Pratt
open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section
set_option maxHeartbeats 1500000

theorem pratt_coupling_one_cdf_bound (m n : Measure ℝ) (η : Measure (ℝ×ℝ))
    [IsProbabilityMeasure η]
    (em : η.map Prod.fst=m) (en : η.map Prod.snd=n)
    (im : PrattCenteredLaw m) (inn : PrattCenteredLaw n) (a ε : ℝ) (ep : 0<ε) :
    m.real (Iic a) ≤ n.real (Iic (a+ε)) + prattCouplingCost η/ε^2 := by
  let A := {v : ℝ×ℝ | v.1≤a}
  let B := {v : ℝ×ℝ | v.2≤a+ε}
  let D := {v : ℝ×ℝ | ε^2≤(v.1-v.2)^2}
  have eA : m.real (Iic a)=η.real A := by
    rw [←em,measureReal_def,Measure.map_apply measurable_fst measurableSet_Iic]
    rfl
  have eB : n.real (Iic (a+ε))=η.real B := by
    rw [←en,measureReal_def,Measure.map_apply measurable_snd measurableSet_Iic]
    rfl
  have incl : A ⊆ B∪D := by
    intro v hv
    by_cases h : v∈B
    · exact Or.inl h
    · right
      change ε^2≤(v.1-v.2)^2
      change v.1≤a at hv
      change ¬v.2≤a+ε at h
      have e : ε≤v.2-v.1 := by linarith
      have e' := pow_le_pow_left₀ ep.le e 2
      exact e'.trans_eq (by ring)
  rw [←em] at im
  rw [←en] at inn
  have iD := (pratt_centered_coupling_integrable η im inn).2.1
  have hk : ε^2*η.real D ≤ prattCouplingCost η :=
    mul_meas_ge_le_integral_of_nonneg (Filter.Eventually.of_forall (fun _=>sq_nonneg _)) iD (ε^2)
  have hD : η.real D≤prattCouplingCost η/ε^2 :=
    (le_div_iff₀ (pow_pos ep _)).mpr (by rwa [mul_comm])
  rw [eA,eB]
  exact (measureReal_mono incl).trans ((measureReal_union_le _ _).trans
    (add_le_add_left hD _))

def PrattArbitrarilyClose (m n : Measure ℝ) : Prop :=
  ∀ δ : ℝ, 0<δ → ∃ η : Measure (ℝ×ℝ), IsProbabilityMeasure η ∧
    η.map Prod.fst=m ∧ η.map Prod.snd=n ∧ prattCouplingCost η<δ

private theorem pratt_close_cdf_one_side (m n : Measure ℝ) [IsProbabilityMeasure n]
    (im : PrattCenteredLaw m) (inn : PrattCenteredLaw n) (close : PrattArbitrarilyClose m n)
    (a : ℝ) : m.real (Iic a)≤n.real (Iic a) := by
  have le_eps (ε : ℝ) (ep : 0<ε) : m.real (Iic a)≤n.real (Iic (a+ε)) := by
    by_contra! h
    let δ := m.real (Iic a)-n.real (Iic (a+ε))
    have dp : 0<δ := sub_pos.mpr h
    obtain ⟨η,hη,e1,e2,cost⟩ := close (δ*ε^2) (by positivity)
    letI := hη
    have Markov := pratt_coupling_one_cdf_bound m n η e1 e2 im inn a ε ep
    have b : prattCouplingCost η/ε^2<δ := (div_lt_iff₀ (pow_pos ep _)).mpr cost
    dsimp [δ] at b
    linarith
  let E (j : ℕ) := Iic (a+1/((j:ℝ)+1))
  have hanti : Antitone E := by
    intro i j ij
    apply Iic_subset_Iic.mpr
    have hij : (i:ℝ)+1≤(j:ℝ)+1 := by exact_mod_cast Nat.add_le_add_right ij 1
    exact add_le_add_left (one_div_le_one_div_of_le (by positivity) hij) _
  have hE : (⋂ j,E j)=Iic a := by
    ext x
    constructor
    · intro h
      have h0 : Tendsto (fun j : ℕ=>a+1/((j:ℝ)+1)) atTop (𝓝 a) := by
        simpa only [add_zero] using tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
      change x≤a
      apply ge_of_tendsto h0
      exact Filter.Eventually.of_forall fun j=>Set.mem_iInter.mp h j
    · intro h
      change x≤a at h
      apply Set.mem_iInter.mpr
      intro j
      change x≤a+1/((j:ℝ)+1)
      exact h.trans (le_add_of_nonneg_right (by positivity))
  have hlim := tendsto_measure_iInter_atTop (μ:=n)
    (fun _=>measurableSet_Iic.nullMeasurableSet) hanti ⟨0,measure_ne_top _ _⟩
  rw [hE] at hlim
  have hf := (ENNReal.tendsto_toReal (measure_ne_top n (Iic a))).comp hlim
  exact ge_of_tendsto hf (Filter.Eventually.of_forall fun j : ℕ => le_eps (1/((j:ℝ)+1)) (by positivity))

theorem pratt_measure_eq_of_arbitrarily_close_couplings (m n : Measure ℝ)
    [IsProbabilityMeasure m] [IsProbabilityMeasure n]
    (im : PrattCenteredLaw m) (inn : PrattCenteredLaw n) (close : PrattArbitrarilyClose m n) :
    m=n := by
  have swapped : PrattArbitrarilyClose n m := by
    intro δ dp
    obtain ⟨η,hη,em,en,h⟩ := close δ dp
    letI := hη
    refine ⟨η.map Prod.swap,isProbabilityMeasure_map measurable_swap.aemeasurable,?_,?_,?_⟩
    · rw [Measure.map_map measurable_fst measurable_swap]
      exact en
    · rw [Measure.map_map measurable_snd measurable_swap]
      exact em
    · unfold prattCouplingCost at h ⊢
      rw [integral_map measurable_swap.aemeasurable ((measurable_fst.sub measurable_snd).pow_const 2).aestronglyMeasurable]
      convert h using 1
      congr 1
      funext x
      simp only [Prod.fst_swap,Prod.snd_swap]
      ring
  apply Measure.ext_of_Iic
  intro a
  have e := le_antisymm (pratt_close_cdf_one_side m n im inn close a)
    (pratt_close_cdf_one_side n m inn im swapped a)
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top m _) (measure_ne_top n _)).mp e

theorem pratt_binary_centered_law_unique (m n : Measure ℝ)
    [IsProbabilityMeasure m] [IsProbabilityMeasure n]
    (im : PrattCenteredLaw m) (in' : PrattCenteredLaw n)
    (fm : prattBinaryLawStep m=m) (fn : prattBinaryLawStep n=n) : m=n := by
  apply pratt_measure_eq_of_arbitrarily_close_couplings m n im in'
  let η (k : ℕ) := prattBinaryCoupleStep^[k] (m.prod n)
  have ηs (k : ℕ) : η (k+1)=prattBinaryCoupleStep (η k) := Function.iterate_succ_apply' _ _ _
  have hp (k : ℕ) : IsProbabilityMeasure (η k) := by
    induction k with
    | zero => change IsProbabilityMeasure (m.prod n); infer_instance
    | succ k ih => rw [ηs]; letI := ih; infer_instance
  have marg (k : ℕ) : (η k).map Prod.fst=m ∧ (η k).map Prod.snd=n := by
    induction k with
    | zero => change (m.prod n).map Prod.fst=m ∧ (m.prod n).map Prod.snd=n; simp
    | succ k ih =>
      letI := hp k
      rw [ηs,pratt_binary_couple_first,pratt_binary_couple_second,ih.1,ih.2,fm,fn]
      exact ⟨rfl,rfl⟩
  have cost (k : ℕ) : prattCouplingCost (η k)=(2/3 : ℝ)^k*prattCouplingCost (η 0) := by
    induction k with
    | zero => simp
    | succ k ih =>
      letI := hp k
      rw [ηs,pratt_coupled_step_contracts_cost _ ((marg k).1.symm ▸ im)
        ((marg k).2.symm ▸ in'),ih,pow_succ]
      ring
  intro δ dp
  have ht : Tendsto (fun k=>prattCouplingCost (η k)) atTop (𝓝 0) := by
    rw [show (fun k => prattCouplingCost (η k)) =
      (fun k => (2/3:ℝ)^k*prattCouplingCost (η 0)) from funext cost]
    simpa only [zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ)≤2/3) (by norm_num)).mul_const
        (prattCouplingCost (η 0))
  obtain ⟨k,hk⟩ := (ht.eventually_lt_const dp).exists
  exact ⟨η k,hp k,(marg k).1,(marg k).2,hk⟩

#print axioms pratt_binary_centered_law_unique
end
end Pratt
