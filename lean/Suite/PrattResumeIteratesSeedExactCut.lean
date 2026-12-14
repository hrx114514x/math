import Suite.PrattResumeIteratesSeedFixedBonferroni
import Suite.PrattResumeIteratesSeedFixedStripeInduction

namespace Pratt
open scoped BigOperators
open Classical
noncomputable section
set_option maxHeartbeats 5000000

/-- The source trims the first child at P^θ, not at p^θ; all
subsequent links use their actual parent. This is the exact top cut
of the checked finite family, represented by its first list entry. -/
def prattFixedOriginalWords (M : ℕ) (A : Finset ℕ) (θ : ℝ) (k p : ℕ) : Finset (List ℕ) :=
  (prattFixedSpreadWords A θ k p).filter
    (fun w=>∀ q∈w.head?, (q:ℝ)≤(M:ℝ)^θ)

theorem pratt_fixed_original_first_child (M k p : ℕ) (A : Finset ℕ) (θ : ℝ)
    (hp : p.Prime) (hMp : M≤p) (hθ : 0≤θ) :
    prattFixedOriginalWords M A θ (k+1) p=
      ((p-1).primeFactors.filter (fun q : ℕ => (q:ℝ)≤(M:ℝ)^θ)).biUnion
        (fun q=>(prattFixedSpreadWords A θ k q).image (List.cons q)) := by
  unfold prattFixedOriginalWords
  rw [prattFixedSpreadWords,if_pos hp]
  ext w
  constructor
  · intro hw
    obtain ⟨hwC,hwHd⟩ := Finset.mem_filter.mp hw
    obtain ⟨q,hq,hwI⟩ := Finset.mem_biUnion.mp hwC
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hwI
    have hQM : (q:ℝ)≤(M:ℝ)^θ := hwHd q (by simp)
    exact Finset.mem_biUnion.mpr ⟨q,Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hq).1,hQM⟩,
      Finset.mem_image.mpr ⟨v,hv,rfl⟩⟩
  · intro hw
    obtain ⟨q,hq,hwI⟩ := Finset.mem_biUnion.mp hw
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hwI
    obtain ⟨hqD,hqM⟩ := Finset.mem_filter.mp hq
    have hSub : (M:ℝ)^θ≤(p:ℝ)^θ :=
      Real.rpow_le_rpow (by positivity) (by exact_mod_cast hMp) hθ
    exact Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨q,
      Finset.mem_filter.mpr ⟨hqD,hqM.trans hSub⟩,Finset.mem_image.mpr ⟨v,hv,rfl⟩⟩,by simpa⟩

/-- Actual ordered collision Bonferroni for the manuscript's stricter
first edge, preserving the same ordinal bottom stripe. -/
theorem pratt_fixed_original_stripe_induction_count (X j k M : ℕ) (A : Finset ℕ)
    (θ : ℝ) (e : PrattIteratesSeedChoice) (hk : k<j)
    (hA : ∀ q∈A,PrattIteratesSeedAt X e (j-k) q) :
    (∑ p∈prattSeedPrimeDyad M,((prattFixedOriginalWords M A θ k p).card:ℝ)) -
      (∑ p∈prattSeedPrimeDyad M,(((prattFixedOriginalWords M A θ k p).offDiag.card):ℝ))/2 ≤
      (((prattSeedPrimeDyad M).filter (fun p=>PrattIteratesSeedAt X e j p)).card:ℝ) := by
  let S := prattSeedPrimeDyad M
  let W (p : ℕ) := prattFixedOriginalWords M A θ k p
  let G := S.filter (fun p=>PrattIteratesSeedAt X e j p)
  have H (p : ℕ) (hp : p∈S) :
      ((W p).card:ℝ)-(((W p).offDiag.card):ℝ)/2 ≤ if p∈G then (1:ℝ) else 0 := by
    by_cases h : p∈G
    · rw [if_pos h]
      rw [Finset.offDiag_card,Nat.cast_sub (by
        have HH : (W p).card ≤ (W p).card * (W p).card :=
          by cases H : (W p).card with
             | zero => simp
             | succ n => exact Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
        exact HH),Nat.cast_mul]
      by_cases h₂ : (W p).card≤1
      · have H₂ : ((W p).card:ℝ)≤1 := by exact_mod_cast h₂
        have H₀ : (0:ℝ)≤((W p).card:ℝ) := by positivity
        nlinarith only [H₂,H₀,mul_nonneg H₀ (sub_nonneg.mpr H₂)]
      · have H₂ : (2:ℝ)≤((W p).card:ℝ) := by exact_mod_cast Nat.succ_le_of_lt (lt_of_not_ge h₂)
        have H₁ : (1:ℝ)≤((W p).card:ℝ) := by linarith
        nlinarith only [mul_nonneg (sub_nonneg.mpr H₂) (sub_nonneg.mpr H₁)]
    · rw [if_neg h]
      have hW : W p=∅ := Finset.eq_empty_iff_forall_not_mem.mpr (by
        intro w hw
        obtain ⟨q,hq,hC⟩ := (pratt_fixed_spread_words_length_chain A θ k p w (Finset.mem_filter.mp hw).1).2
        exact h (Finset.mem_filter.mpr ⟨hp,pratt_seed_at_concat X j k q p e hk (hA q hq) hC⟩))
      simp [hW]
  change (∑ p∈S,((W p).card:ℝ))-(∑ p∈S,(((W p).offDiag.card):ℝ))/2 ≤ (G.card:ℝ)
  rw [div_eq_mul_inv,Finset.sum_mul,←Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ p∈S,if p∈G then (1:ℝ) else 0 := by
      apply Finset.sum_le_sum
      intro p hp
      simpa only [div_eq_mul_inv] using H p hp
    _ = _ := by
      rw [←Finset.sum_filter]
      have hi : S.filter (fun p=>p∈G)=G :=
        Finset.filter_mem_eq_inter.trans (Finset.inter_eq_right.mpr (Finset.filter_subset _ _))
      rw [hi]
      simp

#print axioms pratt_fixed_original_first_child
#print axioms pratt_fixed_original_stripe_induction_count
end
end Pratt

