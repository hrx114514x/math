import Suite.FranklV10ShiftMarkers

namespace FranklV10ShiftCrossEntropy
open Finset Real FranklV10Coupling
noncomputable section
variable {I : Type*}

/-- Gibbs inequality for genuinely finite probabilities, including
zero cells and general strictly positive reference on observed mass. -/
theorem finite_cross_entropy_dominates (S : Finset I) (p q : I→ℝ)
    (hp : ∀ i∈S,0≤p i) (hq : ∀ i∈S,0≤q i)
    (hpT : ∑ i∈S,p i=1) (hqT : ∑ i∈S,q i=1)
    (hpos : ∀ i∈S,0<p i → 0<q i) :
    (∑ i∈S,entropyTerm (p i))≤∑ i∈S,-(p i*log (q i)) := by
  have hh (i : I) (hi : i∈S) :
      p i-q i≤(-(p i*log (q i)))-entropyTerm (p i) := by
    rcases eq_or_lt_of_le (hp i hi) with h|h
    · rw [← h]
      simp [entropyTerm,hq i hi]
    · have hn := hpos i hi h
      have hlog := log_le_sub_one_of_pos (div_pos hn h)
      rw [log_div hn.ne' h.ne'] at hlog
      have hmul := mul_le_mul_of_nonneg_left hlog h.le
      have he : p i*(q i/p i-1)=q i-p i := by field_simp
      rw [he] at hmul
      unfold entropyTerm
      nlinarith only [hmul]
  have h := sum_le_sum (fun i hi => hh i hi)
  rw [sum_sub_distrib,sum_sub_distrib,hpT,hqT,sub_self] at h
  exact sub_nonneg.mp h

/-- The exact upper surplus from a support-relative reference:
any supported output cross entropy is bounded by the maximum surprisal. -/
theorem finite_cross_entropy_cap (S : Finset I) (p q : I→ℝ) {D : ℝ}
    (hp : ∀ i∈S,0≤p i) (hpT : ∑ i∈S,p i=1) (hc : ∀ i∈S,-log (q i)≤D) :
    (∑ i∈S,-(p i*log (q i)))≤D := by
  have hh (i : I) (hi : i∈S) : -(p i*log (q i))≤p i*D := by
    rw [← mul_neg]
    exact mul_le_mul_of_nonneg_left (hc i hi) (hp i hi)
  have h := sum_le_sum (fun i hi => hh i hi)
  rwa [← sum_mul,hpT,one_mul] at h

end
end FranklV10ShiftCrossEntropy
#print axioms FranklV10ShiftCrossEntropy.finite_cross_entropy_dominates
#print axioms FranklV10ShiftCrossEntropy.finite_cross_entropy_cap
