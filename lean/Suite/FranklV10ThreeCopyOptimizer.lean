import Suite.FranklV10ThreeCopyLift
import Suite.FranklV10MaskedCurveOptimizer

namespace FranklV10ThreeCopyOptimizer
open Set Finset FranklV10Coupling FranklV10MaskedCoarsen FranklV10MaskedCoarsenTower
open FranklV10MaskedJointChain
noncomputable section
variable {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

def couplingDomain (j : ℕ) (p : A→ℝ) : Set ((Fin j→A)→ℝ) :=
  {L | (∀ x,0≤L x∧L x≤1) ∧ (∑ x,L x=1) ∧
    ∀ (i : Fin j) (a : A),fiberMass Finset.univ L (fun x => x i) a=p a}

theorem finite_coupling_compact (j : ℕ) (p : A→ℝ) : IsCompact (couplingDomain j p) := by
  let C : Set ((Fin j→A)→ℝ) := Set.univ.pi (fun _ : Fin j→A => Icc (0:ℝ) 1)
  let N : Set ((Fin j→A)→ℝ) := {L | ∑ x,L x=1}
  let R : Set ((Fin j→A)→ℝ) := ⋂ (i : Fin j) (a : A),
    {L | fiberMass Finset.univ L (fun x => x i) a=p a}
  have hC : IsCompact C := isCompact_univ_pi (fun _ => isCompact_Icc)
  have hN : IsClosed N := isClosed_eq (continuous_finset_sum _ (fun _ _ => continuous_apply _)) continuous_const
  have hR : IsClosed R := isClosed_iInter (fun _ => isClosed_iInter (fun _ =>
    isClosed_eq (continuous_finset_sum _ (fun _ _ => continuous_apply _)) continuous_const))
  have he : couplingDomain j p=C∩(N∩R) := by
    ext L
    simp [couplingDomain,C,N,R,Pi.le_def,forall_and]
  rw [he]
  exact hC.inter_right (hN.inter hR)

def diagonalLaw (j : ℕ) (p : A→ℝ) : (Fin j→A)→ℝ :=
  fiberMass Finset.univ p (fun a _ => a)

theorem diagonal_coupling_feasible (j : ℕ) (p : A→ℝ) (hp : ∀ a,0≤p a)
    (hP : ∑ a,p a=1) :
    diagonalLaw j p∈couplingDomain j p := by
  have hN : ∑ x,diagonalLaw j p x=1 := by
    rw [← hP]
    exact sum_fiberwise_of_maps_to
      (g := fun a (_ : Fin j) => a) (s := Finset.univ) (t := Finset.univ) (by intro _ _; simp) p
  have hn (x : Fin j→A) : 0≤diagonalLaw j p x := mass_nonneg _ _ _ _ (fun a _ => hp a)
  refine ⟨fun x => ⟨hn x,?_⟩,hN,?_⟩
  · rw [← hN]
    exact single_le_sum (fun y _ => hn y) (Finset.mem_univ x)
  · intro i a
    unfold diagonalLaw
    have hh := (fiber_coarsen Finset.univ p (fun z (_ : Fin j) => z) (fun x => x i) a).symm
    have he : fiberMass Finset.univ p (id : A→A) a=p a := by
      unfold fiberMass
      rw [show Finset.univ.filter (fun w : A => id w = a) = {a} by ext w; simp]
      simp
    exact hh.trans he

theorem finite_coupling_objective_continuous (j : ℕ) (f : (Fin j→A)→B) :
    Continuous (fun L : (Fin j→A)→ℝ => obsEntropy Finset.univ L f) := by
  unfold obsEntropy fiberMass
  apply continuous_finset_sum _
  intro a _
  exact entropyTerm_continuous.comp (continuous_finset_sum _ (fun _ _ => continuous_apply _))

/-- Actual maximum entropy among all j-arm couplings of the fixed
finite marginal law, for any finite-output operation. -/
theorem finite_coupling_entropy_max (j : ℕ) (p : A→ℝ) (f : (Fin j→A)→B)
    (hp : ∀ a,0≤p a) (hP : ∑ a,p a=1) :
    ∃ L∈couplingDomain j p,IsMaxOn (fun K => obsEntropy Finset.univ K f) (couplingDomain j p) L :=
  (finite_coupling_compact j p).exists_isMaxOn ⟨_,diagonal_coupling_feasible j p hp hP⟩
    (finite_coupling_objective_continuous j f).continuousOn

end
end FranklV10ThreeCopyOptimizer
#print axioms FranklV10ThreeCopyOptimizer.finite_coupling_entropy_max
