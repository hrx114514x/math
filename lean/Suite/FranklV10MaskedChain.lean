import Suite.FranklV10MaskedConstants

namespace FranklV10MaskedChain
open Real Finset FranklV10Coupling FranklV10MaskedConstants
noncomputable section

/-- Exact weighted binary conditional entropy identity for two nonnegative
cell masses, with the zero-mass convention used by the manuscript. -/
theorem entropy_mass_split {p q : ℝ} (hp : 0≤p) (hq : 0≤q) :
    entropyTerm p+entropyTerm q =
      entropyTerm (p+q)+(p+q)*bitEntropy (p/(p+q)) := by
  rcases eq_or_lt_of_le hp with rfl|hp'
  · unfold bitEntropy entropyTerm
    simp
  rcases eq_or_lt_of_le hq with rfl|hq'
  · have hd : p/p=1 := div_self hp'.ne'
    unfold bitEntropy entropyTerm
    simp [hd]
  have hsum : 0<p+q := add_pos hp' hq'
  have he : 1-p/(p+q)=q/(p+q) := by field_simp [hsum.ne'] <;> ring
  unfold bitEntropy entropyTerm
  rw [he,log_div hp'.ne' hsum.ne',log_div hq'.ne' hsum.ne']
  have hmul (t : ℝ) : (p+q)*(t/(p+q))=t := by field_simp
  rw [mul_add, mul_neg, mul_neg, ← mul_assoc, ← mul_assoc,hmul,hmul]
  ring

/-- The actual Shannon entropy telescoping for a finite partition with one
binary extension. No probabilistic positivity apart from nonnegative masses. -/
theorem entropy_binary_chain {I : Type*} (S : Finset I) (p q : I→ℝ)
    (hp : ∀ i∈S,0≤p i) (hq : ∀ i∈S,0≤q i) :
    (∑ i∈S,(entropyTerm (p i)+entropyTerm (q i))) =
      (∑ i∈S,entropyTerm (p i+q i))+
        (∑ i∈S,(p i+q i)*bitEntropy (p i/(p i+q i))) := by
  rw [← sum_add_distrib]
  exact sum_congr rfl (fun i hi => entropy_mass_split (hp i hi) (hq i hi))

end
end FranklV10MaskedChain
#print axioms FranklV10MaskedChain.entropy_binary_chain
