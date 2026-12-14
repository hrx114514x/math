import Suite.FranklV10MaskedPriorityMeasurable

namespace FranklV10MaskedPrioritySimpleCost
open Set Finset MeasureTheory FranklV10MaskedConstants FranklV10MaskedConcreteChain FranklV10MaskedInfoLocal
open FranklV10MaskedWorld FranklV10MaskedOrderedBenchmark FranklV10MaskedOrderedThreshold
open FranklV10MaskedThresholdActual FranklV10MaskedThresholdProbability FranklV10MaskedInformation
open FranklV10MaskedPriorityTheorem FranklV10MaskedPriorityMeasurable
open FranklV10MaskedSubsetSharp FranklV10MaskedDeficitIncrement FranklV10MaskedFixedThresholdBound
noncomputable section
variable {U V K : Type*} {n : ℕ} [MeasurableSpace K]
local instance historyDecEq (k : ℕ) : DecidableEq (History k) := Classical.decEq _

def prioritySimpleCost (X : Words U) (ord : (Fin n→K)→Fin n≃Fin n) (b₀ : K→ℝ)
    (t : ℝ) (u : Fin n→K) :=
  let X' := permWords X (ord u)
  ∑ i : Fin n,bitEntropy t*(∑ h : History i,prefixMass X'.support X'.mass X'.bit i h*
    max (nextForecast X'.support X'.mass X'.bit i h-b₀ (u (ord u i))) 0)

theorem sharper_cost_le_simple (X : Words U) (Y : Words V) (ord : (Fin n→K)→Fin n≃Fin n)
    (b₀ : K→ℝ) (t : ℝ) (ht : ∀ i : Fin n,siteRate Y.support Y.mass Y.bit i=t) (u : Fin n→K) :
    priorityC X Y ord b₀ u≤prioritySimpleCost X ord b₀ t u := by
  unfold priorityC prioritySimpleCost comparisonCost
  dsimp only
  simp only [thresholdSchedule_fin]
  apply sum_le_sum
  intro i _
  apply mul_le_mul_of_nonneg_right
  · have hn := conditional_entropy_nonneg Y.support Y.mass
      (FranklV10MaskedSubsetDeficit.viewSubset (Finset.univ.erase i)
        (fun (v : V) (j : Fin n) => (permWords Y (ord u)).bit v j))
      (fun v => (permWords Y (ord u)).bit v i) Y.nn
    unfold informationWith
    have hh := (permWords_rate Y (ord u) i).trans (ht (ord u i))
    change (siteRate Y.support Y.mass (permWords Y (ord u)).bit i)=t at hh
    change bitEntropy (siteRate Y.support Y.mass (permWords Y (ord u)).bit i)-_≤_
    rw [hh]
    exact sub_le_self _ hn
  · apply sum_nonneg
    intro h _
    apply mul_nonneg _ (le_max_right _ _)
    rw [← fiber_prefix]
    exact FranklV10MaskedCoarsenTower.mass_nonneg _ _ _ _ X.nn

theorem fixed_simple_cost_integrable (μ : Measure K) [IsProbabilityMeasure μ]
    (X : Words U) (e : Fin n≃Fin n) (b₀ : K→ℝ) (t : ℝ)
    (hM : Measurable b₀) (hb₀ : ∀ k,0≤b₀ k) :
    Integrable (prioritySimpleCost X (fun _ => e) b₀ t) (Measure.pi fun _ => μ) := by
  let μP := Measure.pi (fun _ : Fin n => μ)
  let X' := permWords X e
  let m := fun i a => prefixMass X'.support X'.mass X'.bit i a
  let x := fun i a => nextForecast X'.support X'.mass X'.bit i a
  let F := fun (i : Fin n) (a : History i) (u : Fin n→K) => max (x i a-b₀ (u (e i))) 0
  have hF (i : Fin n) (a : History i) : Integrable (F i a) μP := by
    have hm : Measurable (F i a) :=
      (measurable_const.sub (hM.comp (measurable_pi_apply (e i)))).max measurable_const
    apply (integrable_const (1:ℝ)).mono' hm.aestronglyMeasurable
    exact ae_of_all μP (fun u => by
      have hx : x i a≤1 := (nextForecast_unit X'.support X'.mass X'.bit X'.nn i a).2
      have h : 0≤F i a u := le_max_right _ _
      rw [Real.norm_eq_abs,abs_of_nonneg h]
      exact max_le (by linarith [hb₀ (u (e i))]) zero_le_one)
  change Integrable (fun u => ∑ i : Fin n,bitEntropy t*(∑ a : History i,m i a*F i a u)) μP
  exact integrable_finset_sum _ (fun i _ => (integrable_finset_sum _ (fun a _ => (hF i a).const_mul (m i a))).const_mul (bitEntropy t))

section
variable [MeasurableSpace (Fin n≃Fin n)] [MeasurableSingletonClass (Fin n≃Fin n)]

theorem measurable_order_simple_cost_integrable (μ : Measure K) [IsProbabilityMeasure μ]
    (X : Words U) (ord : (Fin n→K)→Fin n≃Fin n) (hord : Measurable ord)
    (b₀ : K→ℝ) (t : ℝ) (hM : Measurable b₀) (hb₀ : ∀ k,0≤b₀ k) :
    Integrable (prioritySimpleCost X ord b₀ t) (Measure.pi fun _ => μ) := by
  classical
  let G := fun e : Fin n≃Fin n => prioritySimpleCost X (fun _ => e) b₀ t
  let A := fun e => {u | ord u=e}
  have hA (e : Fin n≃Fin n) : MeasurableSet (A e) :=
    hord (measurableSet_singleton e)
  have hh (e : Fin n≃Fin n) : Integrable ((A e).indicator (G e)) (Measure.pi fun _ => μ) :=
    (fixed_simple_cost_integrable μ X e b₀ t hM hb₀).indicator (hA e)
  have hF := integrable_finset_sum Finset.univ (fun e _ => hh e)
  have he : prioritySimpleCost X ord b₀ t=fun u => ∑ e : Fin n≃Fin n,(A e).indicator (G e) u := by
    funext u
    rw [sum_eq_single (ord u)]
    · rw [indicator_of_mem (a := u) (show u∈A (ord u) from rfl)]
      rfl
    · intro e _ hne
      rw [Set.indicator_of_not_mem (a := u) (show u∉A e from Ne.symm hne)]
    · simp
  rw [he]
  exact hF

end
end
end FranklV10MaskedPrioritySimpleCost
#print axioms FranklV10MaskedPrioritySimpleCost.sharper_cost_le_simple
#print axioms FranklV10MaskedPrioritySimpleCost.measurable_order_simple_cost_integrable
