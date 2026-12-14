import Suite.FKSSamplingCapacityGlobal
import Suite.FKSSamplingExecutableFairHandoff

namespace FKS
open scoped BigOperators
open LeanSuite.SamplingThinning
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false

variable {E V : Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
variable {ed : E→Finset V} {cap : V→ℕ}

namespace CapacityGridSlotInput
variable (A : CapacityGridSlotInput ed cap)

theorem weight_on_input_grid (p : A.Piece) : denominatorGrid A.scale (A.weight p) := by
  refine ⟨(A.numerator p:ℤ),?_⟩
  have h : (A.scale:ℚ)≠0 := ne_of_gt (by exact_mod_cast A.scale_pos)
  simpa only [weight,Int.cast_natCast] using div_mul_cancel₀ (A.numerator p:ℚ) h

theorem weight_den_bits (p : A.Piece) : (A.weight p).den.log2+1≤A.scale.log2+1 := by
  have h := Nat.le_of_dvd A.scale_pos (rational_den_dvd_of_grid A.scale A.scale_pos _ (A.weight_on_input_grid p))
  exact Nat.succ_le_succ ((Nat.le_log2 A.scale_pos.ne').mpr
    ((Nat.log2_self_le (A.weight p).den_pos.ne').trans h))

theorem total_grid_bits :
    samplingInputDenBits A.weight≤Fintype.card A.Piece*(A.scale.log2+1) := by
  unfold samplingInputDenBits
  calc
    _ ≤ ∑ _ : A.Piece,(A.scale.log2+1) := Finset.sum_le_sum (fun p _=>A.weight_den_bits p)
    _ = _ := by simp [nsmul_eq_mul]

theorem exact_piece_polynomial (hcap : ∀ v,cap v≤Fintype.card E) :
    Fintype.card A.Piece≤Fintype.card V*(Fintype.card E)^2 := by
  refine A.piece_count.trans ?_
  calc
    _ ≤ ∑ _ : E,Fintype.card V*Fintype.card E := by
      apply Finset.sum_le_sum
      intro e he
      calc
        _ ≤ ∑ _∈ed e,Fintype.card E := Finset.sum_le_sum (fun v _=>hcap v)
        _ = (ed e).card*Fintype.card E := by simp [nsmul_eq_mul]
        _ ≤ _ := Nat.mul_le_mul_right _ (Finset.card_le_univ _)
    _ = _ := by simp [nsmul_eq_mul]; ring

theorem exact_clone_vertex_polynomial (hcap : ∀ v,cap v≤Fintype.card E) :
    Fintype.card (CapacityClone cap)≤Fintype.card V*Fintype.card E := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  calc
    _ ≤ ∑ _ : V,Fintype.card E := Finset.sum_le_sum (fun v _=>hcap v)
    _ = _ := by simp [nsmul_eq_mul]

#print axioms CapacityGridSlotInput.total_grid_bits
#print axioms CapacityGridSlotInput.exact_piece_polynomial
end CapacityGridSlotInput
end FKS
