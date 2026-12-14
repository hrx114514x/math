import Suite.PrattResumeIteratesSeedSuccessorEnvelopes
import Suite.PrattResumeIteratesSeedActualPairSplit

namespace Pratt
open Set Classical
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 8000000

/-- Actual companion first-separation cross score compared with
the same label sum on the true high-child band. The spread cut may
be dropped only for an upper bound; zero-weight children below it
are removed by exact PrimeChain support. -/
theorem pratt_seed_cross_high_support (P j : ℕ) (θ b : ℝ)
    (A : Finset ℕ) (hA : ∀ r∈A,(P:ℝ)^b≤(r:ℝ)) (f : ℕ→ℝ) (hf : ∀ t,0≤f t) :
    let U := (prattSpreadAllPrimes P).filter (fun q : ℕ=>(P:ℝ)^b≤(q:ℝ))
    let w (q : ℕ) := ((prattFixedSpreadWords A θ j q).card:ℝ)
    (∑ t∈prattSpreadAllPrimes P,prattFixedSpreadCross A θ j t*f t)≤
      ∑ t∈prattSpreadAllPrimes P,∑ p∈U,∑ q∈U,
        if p≠q ∧ p∈(t-1).primeFactors ∧ q∈(t-1).primeFactors then w p*w q*f t else 0 := by
  dsimp only
  let U := (prattSpreadAllPrimes P).filter (fun q : ℕ=>(P:ℝ)^b≤(q:ℝ))
  let w (q : ℕ) := ((prattFixedSpreadWords A θ j q).card:ℝ)
  apply Finset.sum_le_sum
  intro t ht
  obtain ⟨htI,htP⟩ := Finset.mem_filter.mp ht
  have htU := (Finset.mem_Icc.mp htI).2
  let B := (t-1).primeFactors.filter (fun q : ℕ=>(q:ℝ)≤(t:ℝ)^θ)
  let D := B.filter (fun q=>0<w q)
  have hDB : D⊆B := Finset.filter_subset _ _
  have hDU : D⊆U := by
    intro q hq
    obtain ⟨hqB,hqw⟩ := Finset.mem_filter.mp hq
    obtain ⟨hqP,hqD,hq0⟩ := Nat.mem_primeFactors.mp (Finset.mem_filter.mp hqB).1
    have hqt := (Nat.le_of_dvd (Nat.pos_of_ne_zero hq0) hqD).trans ((Nat.sub_le t 1).trans htU)
    change (0:ℝ)<((prattFixedSpreadWords A θ j q).card:ℝ) at hqw
    have hPos : 0<(prattFixedSpreadWords A θ j q).card := by exact_mod_cast hqw
    obtain ⟨u,hu⟩ := Finset.card_pos.mp hPos
    obtain ⟨r,hr,hC⟩ := (pratt_fixed_spread_words_length_chain A θ j q u hu).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hqP.two_le,hqt⟩,hqP⟩,
      (hA r hr).trans (by exact_mod_cast pratt_seed_companion_chain_le hC)⟩
  let step (p q : ℕ) := if p=q then 0 else w p*w q
  have hZero (q : ℕ) (hq : q∈B) (hqD : q∉D) : w q=0 := by
    have H : ¬0<w q := fun h=> hqD (Finset.mem_filter.mpr ⟨hq,h⟩)
    exact le_antisymm (le_of_not_gt H) (by dsimp [w]; positivity)
  have hInner (p : ℕ) : (∑ q∈D,step p q)=∑ q∈B,step p q := by
    apply Finset.sum_subset hDB
    intro q hq hqD
    simp [step,hZero q hq hqD]
  have hBoth : (∑ p∈D,∑ q∈D,step p q)=∑ p∈B,∑ q∈B,step p q := by
    simp_rw [hInner]
    apply Finset.sum_subset hDB
    intro p hp hpD
    simp [step,hZero p hp hpD]
  change (∑ p∈B,∑ q∈B,step p q)*f t≤_
  rw [←hBoth]
  let G (p q : ℕ) := if p≠q ∧ p∈(t-1).primeFactors ∧ q∈(t-1).primeFactors then w p*w q*f t else 0
  have hG (p q : ℕ) : 0≤G p q := by
    unfold G
    split_ifs
    · exact mul_nonneg (mul_nonneg (by dsimp [w]; positivity) (by dsimp [w]; positivity)) (hf t)
    · exact le_rfl
  calc
    _ = ∑ p∈D,∑ q∈D,G p q := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro p hp
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro q hq
      have hpF := (Finset.mem_filter.mp (hDB hp)).1
      have hqF := (Finset.mem_filter.mp (hDB hq)).1
      by_cases he : p=q
      · subst q
        simp [step,G]
      · unfold step G
        rw [if_neg he,if_pos ⟨he,hpF,hqF⟩]
    _ ≤ ∑ p∈D,∑ q∈U,G p q := Finset.sum_le_sum (fun p hp=>
      Finset.sum_le_sum_of_subset_of_nonneg hDU (fun q _ _=>hG p q))
    _ ≤ ∑ p∈U,∑ q∈U,G p q := Finset.sum_le_sum_of_subset_of_nonneg hDU
      (fun p _ _=>Finset.sum_nonneg (fun q _=>hG p q))

#print axioms pratt_seed_cross_high_support
end
end Pratt

