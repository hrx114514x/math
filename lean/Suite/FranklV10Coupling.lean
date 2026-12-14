import Suite.FranklV10WeightedField
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Topology.Order.Compact

namespace FranklV10Coupling
open Finset Real FranklV10WeightedField Set
open scoped Classical Topology
noncomputable section
variable {X P : Type*} [Fintype X] [DecidableEq X] [Fintype P] [DecidableEq P]
variable [Nonempty X] [PartialOrder X]

abbrev Kernel (X : Type*) := X → X → ℝ

/-- Row x is the conditional law of Y given external uniform input x. -/
def admissibleKernel (X : Type*) [Fintype X] [DecidableEq X] [PartialOrder X] :
    Set (Kernel X) :=
  {K | (∀ x y,0≤K x y ∧ K x y≤1) ∧ (∀ x,∑ y,K x y=1) ∧
      (∀ x y,¬y≤x → K x y=0)}

theorem kernel_compact : IsCompact (admissibleKernel X) := by
  let C : Set (Kernel X) := Set.univ.pi (fun _ : X => Set.univ.pi (fun _ : X => Icc (0:ℝ) 1))
  have hC : IsCompact C := isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
  let A : Set (Kernel X) := ⋂ x : X, {K | ∑ y,K x y=1}
  let B : Set (Kernel X) := ⋂ (x : X) (y : X) (_ : ¬y≤x), {K | K x y=0}
  have hA : IsClosed A := by
    dsimp [A]
    exact isClosed_iInter (fun x => isClosed_eq
      (continuous_finset_sum _ (fun y _ => (continuous_apply y).comp (continuous_apply x)))
      continuous_const)
  have hB : IsClosed B := by
    dsimp [B]
    exact isClosed_iInter (fun x => isClosed_iInter (fun y => isClosed_iInter (fun _ =>
      isClosed_eq ((continuous_apply y).comp (continuous_apply x)) continuous_const)))
  have he : admissibleKernel X=C∩(A∩B) := by
    ext K
    simp [admissibleKernel,C,A,B,Pi.le_def,forall_and]
  rw [he]
  exact hC.inter_right (hA.inter hB)

def deterministic (g : X→X) : Kernel X := fun x y => if y=g x then 1 else 0

theorem deterministic_feasible (g : X→X) (hg : ∀ x,g x≤x) :
    deterministic g ∈ admissibleKernel X := by
  refine ⟨(fun _ _ => by unfold deterministic; split_ifs <;> norm_num),?_,?_⟩
  · intro x; simp [deterministic]
  · intro x y h
    have he : y≠g x := fun hh => h (hh ▸ hg x)
    simp [deterministic,he]

def law (prof : X→P) (K : Kernel X) (z : P) : ℝ :=
  (∑ x,∑ y,if prof y=z then K x y else 0)/(Fintype.card X:ℝ)

theorem law_nonneg {prof : X→P} {K : Kernel X} (hK : K∈admissibleKernel X) (z : P) :
    0≤law prof K z := by
  unfold law
  apply div_nonneg _ (by positivity)
  apply sum_nonneg
  intro x _
  apply sum_nonneg
  intro y _
  split_ifs
  · exact (hK.1 x y).1
  · exact le_rfl

theorem law_sum {prof : X→P} {K : Kernel X} (hK : K∈admissibleKernel X) :
    ∑ z,law prof K z=1 := by
  unfold law
  rw [← sum_div,sum_comm]
  have he : (∑ x : X,∑ z : P,∑ y : X,if prof y=z then K x y else 0) =
        Fintype.card X := by
    calc
      _ = ∑ x : X,∑ y : X,K x y := by
        apply sum_congr rfl; intro x _
        rw [sum_comm]
        apply sum_congr rfl; intro y _
        simp
      _ = _ := by simp [hK.2.1,nsmul_eq_mul]
  rw [he,div_self (by positivity)]

theorem law_linear (prof : X→P) (K : Kernel X) (u : P→ℝ) :
    (∑ z,law prof K z*u z) = (∑ x,∑ y,K x y*u (prof y))/(Fintype.card X:ℝ) := by
  unfold law
  simp_rw [div_mul_eq_mul_div]
  rw [← sum_div]
  congr 1
  simp_rw [sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  -- The membership test simply selects z=prof(y).
  classical
  rw [sum_eq_single (prof y)]
  · simp
  · intro z _ hne; simp [Ne.symm hne]
  · simp

def entropyTerm (p : ℝ) : ℝ := -(p*log p)

theorem entropyTerm_continuous : Continuous entropyTerm := by
  have h : Continuous (fun p : ℝ => p*log p) := by
    rw [continuous_iff_continuousAt]
    intro x
    by_cases hx : x=0
    · subst x
      rw [ContinuousAt,zero_mul]
      simp_rw [mul_comm _ (log _)]
      nth_rewrite 1 [← nhdsWithin_univ]
      have he : (Set.univ : Set ℝ) = Set.Iio 0 ∪ Set.Ioi 0 ∪ {0} := by ext; simp [em]
      rw [he,nhdsWithin_union,nhdsWithin_union]
      simp only [nhdsWithin_singleton, sup_le_iff, Filter.nonpos_iff, Filter.tendsto_sup]
      refine ⟨⟨tendsto_log_mul_self_nhdsLT_zero,?_⟩,?_⟩
      · simpa only [rpow_one] using tendsto_log_mul_rpow_nhdsGT_zero zero_lt_one
      · convert tendsto_pure_nhds (fun x : ℝ => log x*x) 0
        simp
    · exact continuous_id'.continuousAt.mul (continuousAt_log hx)
  exact h.neg

theorem entropyTerm_deriv {p : ℝ} (hp : p≠0) :
    HasDerivAt entropyTerm (-log p-1) p := by
  have h := ((hasDerivAt_id p).mul (hasDerivAt_log hp)).neg
  convert h using 1
  simp only [id_eq,one_mul]
  rw [mul_inv_cancel₀ hp]
  ring

def entropy (prof : X→P) (δ : ℝ) (K : Kernel X) :=
  ∑ z,entropyTerm (law prof K z+δ)

theorem entropy_continuous (prof : X→P) (δ : ℝ) : Continuous (entropy prof δ) := by
  unfold entropy law
  apply continuous_finset_sum _
  intro z _
  apply entropyTerm_continuous.comp
  apply Continuous.add _ continuous_const
  apply Continuous.div_const
  apply continuous_finset_sum _
  intro x _
  apply continuous_finset_sum _
  intro y _
  split_ifs
  · exact (continuous_apply y).comp (continuous_apply x)
  · exact continuous_const

theorem entropy_max (prof : X→P) (δ : ℝ) :
    ∃ K∈admissibleKernel X,IsMaxOn (entropy prof δ) (admissibleKernel X) K :=
  kernel_compact.exists_isMaxOn ⟨deterministic id,deterministic_feasible id (fun _ => le_rfl)⟩
    (entropy_continuous prof δ).continuousOn

end
end FranklV10Coupling
#print axioms FranklV10Coupling.entropy_max
