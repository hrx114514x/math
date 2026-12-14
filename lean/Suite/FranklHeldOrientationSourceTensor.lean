import Suite.FranklHeldOrientationFinite
import Suite.FranklV22YZExteriorHeldOrientationSimplex

namespace FranklHeldOrientationSourceTensor
open scoped BigOperators
open Real FranklHeldOrientationFinite
open FranklV22YZExteriorHistoricalSeed (heldOrientationExponent held_orientation_87d9_one_site)
noncomputable section

theorem finite_kl_source {S : Type*} [Fintype S] (p q : S→ℝ)
    (N : ∀ i,0≤p i) (Q : ∀ i,0<q i) :
    KL p q=FranklV22YZEndpointGibbs.KL p q := by
  unfold KL FranklV22YZEndpointGibbs.KL
  apply Finset.sum_congr rfl
  intro i _
  rw [FranklV22ThreeCopyKLGroup.term_log (N i) (Q i),mul_sub]

theorem bernoulli_kl_source {p s : ℝ} (h0 : 0≤p) (h1 : p≤1)
    (s0 : 0<s) (s1 : s<1) :
    KL (ber p h0 h1).p (ber s s0.le s1.le).p=FranklV22YZEarlyCountCurvature.KL p s := by
  unfold KL
  rw [Fintype.sum_bool]
  change FranklV22ThreeCopyKLGroup.term p s+FranklV22ThreeCopyKLGroup.term (1-p) (1-s) = _
  rw [FranklV22ThreeCopyKLGroup.term_log (sub_nonneg.mpr h1) (sub_pos.mpr s1),
      FranklV22ThreeCopyKLGroup.term_log h0 s0]
  unfold FranklV22YZEarlyCountCurvature.KL
  ring

private theorem width_pos {k : ℕ} (K : k=4∨k=8) : 1<k := by omega
private theorem ref_pos {k : ℕ} (K : k=4∨k=8) : 0<(1:ℝ)/(k:ℝ) := by
  have : 0<k := Nat.zero_lt_of_lt (width_pos K)
  positivity
private theorem ref_lt {k : ℕ} (K : k=4∨k=8) : (1:ℝ)/(k:ℝ)<1 := by
  have h : (1:ℝ)<(k:ℝ) := by exact_mod_cast width_pos K
  exact (div_lt_one (zero_lt_one.trans h)).2 h

def sourceUniform {k : ℕ} (K : k=4∨k=8) : Law (Fin k) :=
  uniformFin k (Nat.zero_lt_of_lt (width_pos K))

def sourceBern {k : ℕ} (K : k=4∨k=8) : Law Bool :=
  ber (1/(k:ℝ)) (ref_pos K).le (ref_lt K).le

theorem one_site_no_premise {k : ℕ} (K : k=4∨k=8) (P : Law (Fin k)) :
    (∑ j,KL (ber (P.p j) (P.nonneg j) (prob_le_one P j)).p (sourceBern K).p)≤
      heldOrientationExponent k * KL P.p (sourceUniform K).p := by
  have E (j : Fin k) :
    KL (ber (P.p j) (P.nonneg j) (prob_le_one P j)).p (sourceBern K).p =
      FranklV22YZEarlyCountCurvature.KL (P.p j) (1/(k:ℝ)) :=
    bernoulli_kl_source (P.nonneg j) (prob_le_one P j) (ref_pos K) (ref_lt K)
  simp_rw [E]
  rw [finite_kl_source P.p (sourceUniform K).p P.nonneg (fun j=>ref_pos K)]
  exact held_orientation_87d9_one_site k K P.p P.nonneg P.total

/-- Exact source held-orientation KL contraction on every finite product
of 4- or 8-orientation sites, with no single-site premise left. -/
theorem actual_held_orientation_tensor_4_or_8 {k : ℕ} (K : k=4∨k=8)
    (n : ℕ) (P : Law (Word (Fin k) n)) :
    (∑ j : Fin k,KL (push (mapWord (omission j) n) P.p)
      (productWord (sourceBern K) n).p)≤
      heldOrientationExponent k * KL P.p (productWord (sourceUniform K) n).p :=
  actual_omission_tensor (width_pos K) (heldOrientationExponent k) (one_site_no_premise K) n P

end
end FranklHeldOrientationSourceTensor
#print axioms FranklHeldOrientationSourceTensor.finite_kl_source
#print axioms FranklHeldOrientationSourceTensor.bernoulli_kl_source
#print axioms FranklHeldOrientationSourceTensor.actual_held_orientation_tensor_4_or_8
