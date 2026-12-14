import Suite.FranklV10Coupling
import Suite.FranklV10WeightedActual

namespace FranklV10CouplingEnvelope
open Finset Real Set Filter FranklV10Coupling FranklV10WeightedField
open scoped Classical Topology
noncomputable section
variable {X P : Type*} [Fintype X] [DecidableEq X] [Fintype P] [DecidableEq P]
variable [Nonempty X] [PartialOrder X]

def bestBelow (prof : X→P) (q : P→ℝ) (x : X) : X :=
  (exists_min_image (univ.filter (fun y => y≤x)) (fun y => log (q (prof y)))
    ⟨x,mem_filter.mpr ⟨mem_univ _,le_rfl⟩⟩).choose

theorem bestBelow_spec (prof : X→P) (q : P→ℝ) (x : X) :
    bestBelow prof q x≤x ∧ ∀ y≤x,log (q (prof (bestBelow prof q x)))≤log (q (prof y)) := by
  have h := (exists_min_image (univ.filter (fun y => y≤x)) (fun y => log (q (prof y)))
    ⟨x,mem_filter.mpr ⟨mem_univ _,le_rfl⟩⟩).choose_spec
  exact ⟨(mem_filter.mp h.1).2,fun y hy => h.2 _ (mem_filter.mpr ⟨mem_univ _,hy⟩)⟩

def envelope (prof : X→P) (q : P→ℝ) (x : X) := log (q (prof (bestBelow prof q x)))

theorem envelope_antitone (prof : X→P) (q : P→ℝ) : Antitone (envelope prof q) := by
  intro x y hxy
  exact (bestBelow_spec prof q y).2 _ ((bestBelow_spec prof q x).1.trans hxy)

theorem envelope_partition_le_one (prof : X→P) (q : P→ℝ)
    (hq : ∀ z,0<q z) (hQ : ∑ z,q z=1) :
    partition univ prof (envelope prof q) ≤ 1 := by
  unfold partition
  rw [← hQ]
  calc
    _ ≤ ∑ z ∈ univ.image prof,q z := by
      apply sum_le_sum
      intro z hz
      obtain ⟨x,hx,hxz⟩ := mem_image.mp hz
      have hN : ((univ : Finset X).filter (fun y => prof y=z)).Nonempty := ⟨_,mem_filter.mpr ⟨hx,hxz⟩⟩
      rw [profileWeight,dif_pos hN,← exp_log (hq z),exp_le_exp]
      apply sup'_le
      intro y hy
      have hy' := (mem_filter.mp hy).2
      rw [← hy']
      exact (bestBelow_spec prof q y).2 y le_rfl
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun z _ _ => (hq z).le)

theorem law_deterministic (prof : X→P) (g : X→X) (u : P→ℝ) :
    ∑ z,law prof (deterministic g) z*u z =
      (∑ x,u (prof (g x)))/(Fintype.card X:ℝ) := by
  rw [law_linear]
  congr 1
  apply sum_congr rfl
  intro x _
  unfold deterministic
  simp only [ite_mul,one_mul,zero_mul]
  simp

theorem smooth_cross_le_entropy_plus {prof : X→P} {K : Kernel X}
    (hK : K∈admissibleKernel X) (δ : ℝ) (hδ : 0<δ) :
    let C := 1+(Fintype.card P:ℝ)*δ
    (∑ z,law prof K z*(-log ((law prof K z+δ)/C))) ≤ entropy prof 0 K+log C := by
  dsimp only
  let C := 1+(Fintype.card P:ℝ)*δ
  have hC : 0<C := by dsimp [C]; positivity
  let p := law prof K
  have hle (z : P) : p z*(-log ((p z+δ)/C)) ≤ entropyTerm (p z)+p z*log C := by
    by_cases h : p z=0
    · simp [h,entropyTerm]
    · have hp : 0<p z := lt_of_le_of_ne (law_nonneg hK z) (Ne.symm h)
      have hh := log_le_log hp (show p z≤p z+δ by linarith)
      have hx := mul_le_mul_of_nonneg_left hh hp.le
      rw [log_div (add_pos hp hδ).ne' hC.ne',entropyTerm]
      linarith
  change (∑ z,p z*(-log ((p z+δ)/C))) ≤ _
  calc
    _ ≤ ∑ z,(entropyTerm (p z)+p z*log C) := sum_le_sum (fun z _ => hle z)
    _ = _ := by
      rw [sum_add_distrib,← sum_mul]
      change (∑ z,entropyTerm (law prof K z))+(∑ z,law prof K z)*log C = _
      rw [law_sum hK,one_mul]
      simp [entropy,C]

end
end FranklV10CouplingEnvelope
#print axioms FranklV10CouplingEnvelope.envelope_partition_le_one
#print axioms FranklV10CouplingEnvelope.smooth_cross_le_entropy_plus
