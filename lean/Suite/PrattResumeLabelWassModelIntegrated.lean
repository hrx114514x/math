import Suite.PrattResumeLabelWassSource
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable

namespace Pratt
open MeasureTheory Set Filter
open scoped BigOperators Classical Topology
noncomputable section
set_option maxHeartbeats 2500000

def prattLabelWassModelIntegrand (q : ℕ) (s : ℝ) : ℝ :=
  if q.Prime ∧ (q:ℝ)≤Real.exp s then
    Real.log (q:ℝ)/s*|prattLabelWassProgressionTail s q-1/(((q:ℝ)-1)*s)| else 0

theorem pratt_label_wass_progression_tail_measurable (q : ℕ) :
    Measurable (fun s : ℝ=>prattLabelWassProgressionTail s q) := by
  classical
  have hTerm (r : ℕ) : Measurable (fun s : ℝ=>prattLabelWassProgressionTerm s q r) := by
    by_cases H : q∈children r
    · have HS : MeasurableSet {s : ℝ | Real.exp s<(r:ℝ)} :=
        measurableSet_lt Real.continuous_exp.measurable measurable_const
      unfold prattLabelWassProgressionTerm
      simp only [H,true_and]
      exact measurable_const.ite HS measurable_const
    · simp only [prattLabelWassProgressionTerm,H,false_and,if_false]
      exact measurable_const
  apply measurable_of_tendsto_metrizable (f:=fun n s=>∑ r∈Finset.range n,prattLabelWassProgressionTerm s q r)
  · intro n
    exact Finset.measurable_sum _ (fun r _=>hTerm r)
  · apply tendsto_pi_nhds.mpr
    intro s
    exact (pratt_label_wass_progression_summable s q).hasSum.tendsto_sum_nat

theorem pratt_label_wass_model_integrand_measurable (q : ℕ) :
    Measurable (prattLabelWassModelIntegrand q) := by
  by_cases hq : q.Prime
  · unfold prattLabelWassModelIntegrand
    simp only [hq,true_and]
    have H : MeasurableSet {s : ℝ | (q:ℝ)≤Real.exp s} :=
      measurableSet_le measurable_const Real.continuous_exp.measurable
    have HM : Measurable (fun s : ℝ=>prattLabelWassProgressionTail s q-1/(((q:ℝ)-1)*s)) :=
      (pratt_label_wass_progression_tail_measurable q).sub
        (measurable_const.div (measurable_const.mul measurable_id))
    exact ((measurable_const.div measurable_id).mul (continuous_abs.measurable.comp HM)).ite H measurable_const
  · rw [show prattLabelWassModelIntegrand q = (fun _ : ℝ=>(0:ℝ)) from
      funext (fun _=>if_neg (fun h=>hq h.1))]
    exact measurable_const

/-- The unshifted AP root-model contribution to Eq. (summable)
over s>4, with genuine prime-support threshold. -/
theorem pratt_labels_wass_model_integrated (H : PrattLabelsExternalH) :
    (∀ q,IntegrableOn (prattLabelWassModelIntegrand q) (Ioi (4:ℝ))) ∧
      Summable (fun q : ℕ=>∫ s in Ioi (4:ℝ),prattLabelWassModelIntegrand q s) := by
  obtain ⟨K,hK,HK⟩ := pratt_labels_wass_source H (1/4) (by norm_num) (by norm_num)
  let G (s : ℝ) := K*s^(-(5/4):ℝ)
  let μ := volume.restrict (Ioi (4:ℝ))
  have hG : Integrable G μ := (integrableOn_Ioi_rpow_of_lt (by norm_num : (-(5/4):ℝ)< -1)
    (by norm_num : (0:ℝ)<4)).const_mul K
  have hPos (q : ℕ) (s : ℝ) (hs : 4≤s) : 0≤prattLabelWassModelIntegrand q s := by
    have hS : 0<s := by linarith
    unfold prattLabelWassModelIntegrand
    split <;> first | exact mul_nonneg (div_nonneg (Real.log_natCast_nonneg _) hS.le) (abs_nonneg _) | exact le_rfl
  have hBound (U : Finset ℕ) (s : ℝ) (hs : 4≤s) :
      (∑ q∈U,prattLabelWassModelIntegrand q s)≤G s := by
    let P := prattLabelExpPrimeCut s
    have hQ (q : ℕ) : q∈P ↔ q.Prime ∧ (q:ℝ)≤Real.exp s := by
      constructor
      · intro hq
        have H := Finset.mem_filter.mp hq
        exact ⟨H.2,(Nat.le_floor_iff (Real.exp_pos _).le).mp (Finset.mem_Icc.mp H.1).2⟩
      · intro hq
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hq.1.pos,Nat.le_floor hq.2⟩,hq.1⟩
    have hU : (∑ q∈U,prattLabelWassModelIntegrand q s)=
      ∑ q∈U∩P,prattLabelWassModelIntegrand q s := by
      symm
      apply Finset.sum_subset Finset.inter_subset_left
      intro q hq hOut
      exact if_neg (fun HH=>hOut (Finset.mem_inter.mpr ⟨hq,(hQ q).mpr HH⟩))
    rw [hU]
    refine (Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right (fun q _ _=>hPos q s hs)).trans ?_
    have HE :
        (∑ q∈P,prattLabelWassModelIntegrand q s) =
           (∑ q∈P,Real.log (q:ℝ)*|prattLabelWassProgressionTail s q-1/(((q:ℝ)-1)*s)|)/s := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro q hq
      rw [prattLabelWassModelIntegrand,if_pos ((hQ q).mp hq)]
      ring
    rw [HE]
    have hS : 0<s := by linarith
    exact (div_le_div_of_nonneg_right (HK s hs) hS.le).trans_eq (by
      unfold G
      rw [mul_div_assoc,show s^(-(1/4):ℝ)/s=s^(-(5/4):ℝ) by
        rw [show s^(-(1/4):ℝ)/s=s^(-(1/4):ℝ)/s^(1:ℝ) by rw [Real.rpow_one],
          ←Real.rpow_sub hS]
        congr 1 <;> ring])
  have hae (U : Finset ℕ) : ∀ᵐ s ∂μ, (∑ q∈U,prattLabelWassModelIntegrand q s)≤G s := by
    change ∀ᵐ s ∂volume.restrict (Ioi (4:ℝ)), _
    rw [ae_restrict_iff' measurableSet_Ioi]
    exact Eventually.of_forall (fun s hs=>hBound U s (le_of_lt hs))
  have hInt (q : ℕ) : Integrable (prattLabelWassModelIntegrand q) μ := by
    refine Integrable.mono' hG (pratt_label_wass_model_integrand_measurable q).aestronglyMeasurable ?_
    change ∀ᵐ s ∂volume.restrict (Ioi (4:ℝ)), _
    rw [ae_restrict_iff' measurableSet_Ioi]
    exact Eventually.of_forall (fun s hs=>by
      have HB := hBound {q} s (le_of_lt hs)
      rw [Finset.sum_singleton] at HB
      rw [Real.norm_eq_abs,abs_of_nonneg (hPos q s (le_of_lt hs))]
      exact HB)
  refine ⟨hInt,?_⟩
  apply summable_of_sum_le (c:=∫ s,G s ∂μ)
  · intro q
    apply integral_nonneg_of_ae
    change ∀ᵐ s ∂volume.restrict (Ioi (4:ℝ)), _
    rw [ae_restrict_iff' measurableSet_Ioi]
    exact Eventually.of_forall (fun s hs=>hPos q s (le_of_lt hs))
  · intro U
    rw [←integral_finset_sum U (fun q _=>hInt q)]
    exact integral_mono_ae (integrable_finset_sum U (fun q _=>hInt q)) hG (hae U)


theorem pratt_labels_wass_model_integrated_all (H : PrattLabelsExternalH) :
    (∀ q,IntegrableOn (prattLabelWassModelIntegrand q) (Ioi (0:ℝ))) ∧
      Summable (fun q : ℕ=>∫ s in Ioi (0:ℝ),prattLabelWassModelIntegrand q s) := by
  obtain ⟨hFar,hFars⟩:=pratt_labels_wass_model_integrated H
  let P := prattLabelExpPrimeCut 4
  let m := prattLabelWassModelIntegrand
  let ell := Real.log 2
  let B := (∑' r,prattLabelRootModel r)+1/ell
  have he : 0<ell := Real.log_pos (by norm_num)
  have hB : 0≤B := add_nonneg (tsum_nonneg pratt_label_root_model_nonneg) (by positivity)
  have hTerm (q : ℕ) (s : ℝ) (hs : 0<s) : 0≤m q s ∧ m q s≤B := by
    by_cases h : q.Prime ∧ (q:ℝ)≤Real.exp s
    · have hq₀ : (0:ℝ)<q := by exact_mod_cast h.1.pos
      have hq₂ : (2:ℝ)≤q := by exact_mod_cast h.1.two_le
      have hL : Real.log (q:ℝ)≤s := by
        simpa only [Real.log_exp] using Real.log_le_log hq₀ h.2
      have heL : ell≤Real.log (q:ℝ) := Real.log_le_log (by norm_num) hq₂
      have hRat : Real.log (q:ℝ)/s≤1 := (div_le_iff₀ hs).mpr (by simpa using hL)
      have hRat₀ : 0≤Real.log (q:ℝ)/s := div_nonneg (he.le.trans heL) hs.le
      have hY : 0≤prattLabelWassProgressionTail s q := by
        apply tsum_nonneg
        intro r
        unfold prattLabelWassProgressionTerm
        split <;> first | exact pratt_label_root_model_nonneg _ | exact le_rfl
      have hYb : prattLabelWassProgressionTail s q≤∑' r,prattLabelRootModel r :=
        (pratt_label_wass_progression_summable s q).tsum_le_tsum
          (fun r=>by unfold prattLabelWassProgressionTerm; split <;>
            first | exact le_rfl | exact pratt_label_root_model_nonneg _) pratt_label_root_model_summable
      have hZ : 0≤1/(((q:ℝ)-1)*s) := one_div_nonneg.mpr (mul_nonneg (by linarith) hs.le)
      have hZb : 1/(((q:ℝ)-1)*s)≤1/ell :=
        one_div_le_one_div_of_le he ((heL.trans hL).trans (le_mul_of_one_le_left hs.le (by linarith)))
      change 0≤prattLabelWassModelIntegrand q s ∧ prattLabelWassModelIntegrand q s≤B
      rw [prattLabelWassModelIntegrand,if_pos h]
      refine ⟨mul_nonneg hRat₀ (abs_nonneg _),?_⟩
      apply (mul_le_of_le_one_left (abs_nonneg _) hRat).trans
      exact (abs_sub _ _).trans (add_le_add ((abs_of_nonneg hY).trans_le hYb)
        ((abs_of_nonneg hZ).trans_le hZb))
    · change 0≤prattLabelWassModelIntegrand q s ∧ prattLabelWassModelIntegrand q s≤B
      rw [prattLabelWassModelIntegrand,if_neg h]
      exact ⟨le_rfl,hB⟩
  have hNear (q : ℕ) : IntegrableOn (m q) (Ioc (0:ℝ) 4) := by
    have hC : IntegrableOn (fun _ : ℝ=>B) (Ioc (0:ℝ) 4) :=
      integrableOn_const.mpr (Or.inr (by simp))
    refine Integrable.mono' hC (pratt_label_wass_model_integrand_measurable q).aestronglyMeasurable ?_
    rw [ae_restrict_iff' measurableSet_Ioc]
    exact Eventually.of_forall (fun s hs=>by
      have HH := hTerm q s hs.1
      rw [Real.norm_eq_abs,abs_of_nonneg HH.1]
      exact HH.2)
  have hNearSum : Summable (fun q : ℕ=>∫ s in Ioc (0:ℝ) 4,m q s) := by
    apply summable_of_ne_finset_zero (s:=P)
    intro q hq
    apply integral_eq_zero_of_ae
    change ∀ᵐ s ∂volume.restrict (Ioc (0:ℝ) 4), m q s=0
    rw [ae_restrict_iff' measurableSet_Ioc]
    exact Eventually.of_forall (fun s hs=>by
      unfold m prattLabelWassModelIntegrand
      apply if_neg
      intro HH
      have H := HH.2.trans (Real.exp_le_exp.mpr hs.2)
      exact hq (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨HH.1.pos,Nat.le_floor H⟩,HH.1⟩))
  have hUnion : Ioc (0:ℝ) 4 ∪ Ioi 4=Ioi 0 := by
    ext s
    simp only [mem_union,mem_Ioc,mem_Ioi]
    constructor
    · rintro (H|H)
      · exact H.1
      · linarith
    · intro hs
      by_cases H : s≤4
      · exact Or.inl ⟨hs,H⟩
      · exact Or.inr (lt_of_not_ge H)
  have hDisj : Disjoint (Ioc (0:ℝ) 4) (Ioi 4) := by
    refine Set.disjoint_left.mpr (fun s hs hs' => ?_)
    exact not_lt_of_ge hs.2 hs'
  refine ⟨fun q=>by rw [←hUnion]; exact (hNear q).union (hFar q),?_⟩
  refine (hNearSum.add hFars).congr (fun q=>?_ )
  rw [←hUnion, setIntegral_union hDisj measurableSet_Ioi (hNear q) (hFar q)]

#print axioms pratt_labels_wass_model_integrated_all

#print axioms pratt_labels_wass_model_integrated
end
end Pratt
