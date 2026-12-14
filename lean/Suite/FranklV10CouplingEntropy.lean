import Suite.FranklV10CouplingDerivative
import Suite.FranklV10WeightedActual
import Suite.FranklV10CouplingEnvelope

namespace FranklV10CouplingEntropy
open Finset Real Set Filter FranklV10Coupling FranklV10CouplingDerivative FranklV10WeightedField FranklV10CouplingEnvelope
open scoped Classical Topology
noncomputable section
variable {X P : Type*} [Fintype X] [DecidableEq X] [Fintype P] [DecidableEq P]
variable [Nonempty X] [PartialOrder X]

theorem smoothed_optimum_score (prof : X→P) (W δ : ℝ) (hδ : 0<δ)
    (hfield : ∀ F : X→ℝ,Antitone F →
      W+(∑ x,F x)/(Fintype.card X:ℝ) ≤ log (partition univ prof F)) :
    ∃ K∈admissibleKernel X, W ≤ entropy prof 0 K+log (1+(Fintype.card P:ℝ)*δ) := by
  obtain ⟨K,hK,hmax⟩ := entropy_max prof δ
  let C := 1+(Fintype.card P:ℝ)*δ
  let q := fun z => (law prof K z+δ)/C
  have hC : 0<C := by dsimp [C]; positivity
  have hq z : 0<q z := div_pos (add_pos_of_nonneg_of_pos (law_nonneg hK z) hδ) hC
  have hq₁ : ∑ z,q z=1 := by
    unfold q
    rw [← sum_div,sum_add_distrib,law_sum hK,sum_const,nsmul_eq_mul,card_univ,div_self hC.ne']
  let F := envelope prof q
  let L := deterministic (bestBelow prof q)
  have hL : L∈admissibleKernel X := deterministic_feasible _ (fun x => (bestBelow_spec prof q x).1)
  have hpart := envelope_partition_le_one prof q hq hq₁
  have hZ := FranklV10WeightedActual.partition_pos_of_nonempty (univ : Finset X) prof F
    (show (univ : Finset X).Nonempty from univ_nonempty)
  have hlog := log_nonpos hZ.le hpart
  have he := (hfield F (envelope_antitone prof q)).trans hlog
  have hcross := cross_entropy_optimal hδ hK hL hmax
  change (∑ z,law prof L z*(-log (q z))) ≤ ∑ z,law prof K z*(-log (q z)) at hcross
  have hL' : (∑ z,law prof L z*(-log (q z))) = -((∑ x,F x)/(Fintype.card X:ℝ)) := by
    change (∑ z,law prof (deterministic (bestBelow prof q)) z*(-log (q z))) = _
    rw [law_deterministic]
    change (∑ x,-F x)/(Fintype.card X:ℝ) = _
    rw [sum_neg_distrib,neg_div]
  rw [hL'] at hcross
  have hh := smooth_cross_le_entropy_plus hK δ hδ (prof := prof)
  exact ⟨K,hK,le_trans (by linarith only [he]) (hcross.trans hh)⟩

/-- Entropic coupling principle: once the external-field inequality holds,
there is an actual finite monotone coupling with uniform upper input and
profile entropy at least the stated charge. -/
theorem entropy_coupling (prof : X→P) (W : ℝ)
    (hfield : ∀ F : X→ℝ,Antitone F →
      W+(∑ x,F x)/(Fintype.card X:ℝ) ≤ log (partition univ prof F)) :
    ∃ K∈admissibleKernel X,W≤entropy prof 0 K := by
  obtain ⟨K,hK,hmax⟩ := entropy_max prof 0
  refine ⟨K,hK,?_⟩
  by_contra! h
  let ε := (W-entropy prof 0 K)/2
  have he : 0<ε := by dsimp [ε]; linarith
  letI : Nonempty P := ⟨prof (Classical.choice ‹Nonempty X›)⟩
  have hp : (0:ℝ)<Fintype.card P := by positivity
  let δ := (exp ε-1)/(Fintype.card P:ℝ)
  have hδ : 0<δ := div_pos (sub_pos.mpr (one_lt_exp_iff.mpr he)) hp
  obtain ⟨L,hL,hscore⟩ := smoothed_optimum_score prof W δ hδ hfield
  have hL' := hmax hL
  change entropy prof 0 L ≤ entropy prof 0 K at hL'
  have hlog : log (1+(Fintype.card P:ℝ)*δ)=ε := by
    dsimp [δ]
    rw [← mul_div_assoc,mul_div_cancel_left₀ _ hp.ne']
    rw [show 1+(exp ε-1)=exp ε by ring,log_exp]
  rw [hlog] at hscore
  dsimp [ε] at hscore
  linarith only [hscore,hL',h]

end
end FranklV10CouplingEntropy
#print axioms FranklV10CouplingEntropy.entropy_coupling
