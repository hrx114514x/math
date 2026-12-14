import Suite.FranklV10MaskedConcreteChain

namespace FranklV10MaskedConcreteTotal
open Finset FranklV10Coupling FranklV10MaskedConstants FranklV10MaskedProduct FranklV10MaskedConcreteChain
noncomputable section
variable {W : Type*}

theorem empty_prefix_entropy (S : Finset W) (p : W→ℝ) (bits : W→ℕ→Bool)
    (hp : ∑ w∈S,p w=1) : prefixEntropy S p bits 0 = 0 := by
  have hmass (h : History 0) : prefixMass S p bits 0 h=1 := by
    change Unit at h
    cases h
    unfold prefixMass eventMass
    simpa only [trace,if_pos rfl] using hp
  unfold prefixEntropy
  simp [hmass,entropyTerm,Real.log_one]

/-- Exact entropy chain for a normalized finite law on full concrete
binary words, by summing the actual conditional forecast entropy. -/
theorem concrete_entropy_chain (S : Finset W) (p : W→ℝ) (bits : W→ℕ→Bool)
    (hn : ∀ w∈S,0≤p w) (hp : ∑ w∈S,p w=1) (n : ℕ) :
    prefixEntropy S p bits n =
      ∑ k∈range n,∑ h : History k,prefixMass S p bits k h*
        bitEntropy (appendedMass S p bits k h true/prefixMass S p bits k h) := by
  calc
    _ = prefixEntropy S p bits n-prefixEntropy S p bits 0 := by
      rw [empty_prefix_entropy S p bits hp,sub_zero]
    _ = ∑ k∈range n,(prefixEntropy S p bits (k+1)-prefixEntropy S p bits k) :=
      (sum_range_sub (prefixEntropy S p bits) n).symm
    _ = _ := sum_congr rfl (fun k _ => prefix_entropy_increment S p bits hn k)

end
end FranklV10MaskedConcreteTotal
#print axioms FranklV10MaskedConcreteTotal.concrete_entropy_chain
