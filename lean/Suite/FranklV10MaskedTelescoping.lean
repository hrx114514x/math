import Suite.FranklV10MaskedChain
import Suite.FranklV10MaskedCondition

namespace FranklV10MaskedTelescoping
open Finset FranklV10Coupling FranklV10MaskedConstants FranklV10MaskedChain FranklV10MaskedCondition
noncomputable section

/-- Entropy along a finite binary history tree, expressed as actual
nonnegative success/failure cell masses. Merging each pair of children
recovers the prefix masses and is sufficient for an exact chain ledger. -/
theorem entropy_binary_history {I : Type*} (n : ℕ) (H : ℕ→ℝ) (C : ℕ→Finset I)
    (yes no : ℕ→I→ℝ)
    (h₀ : H 0=0)
    (hbefore : ∀ k<n,H k=∑ i∈C k,entropyTerm (yes k i+no k i))
    (hafter : ∀ k<n,H (k+1)=∑ i∈C k,(entropyTerm (yes k i)+entropyTerm (no k i)))
    (hyes : ∀ k<n,∀ i∈C k,0≤yes k i) (hno : ∀ k<n,∀ i∈C k,0≤no k i) :
    H n = ∑ k∈range n,∑ i∈C k,(yes k i+no k i)*bitEntropy (yes k i/(yes k i+no k i)) := by
  have he (k : ℕ) (hk : k∈range n) :
      H (k+1)-H k=∑ i∈C k,(yes k i+no k i)*bitEntropy (yes k i/(yes k i+no k i)) := by
    obtain hk' := mem_range.mp hk
    rw [hbefore k hk',hafter k hk',entropy_binary_chain (C k) (yes k) (no k) (hyes k hk') (hno k hk')]
    ring
  rw [← sum_congr rfl he,sum_range_sub,h₀,sub_zero]

/-- Refine each history cell into finer disclosed histories, and sum
the resulting conditional-entropy lower bound. -/
theorem sum_entropy_refining {I J : Type*} (T : Finset J) (C : J→Finset I)
    (m q : J→I→ℝ)
    (hm : ∀ j∈T,∀ i∈C j,0≤m j i) (hq : ∀ j∈T,∀ i∈C j,0≤q j i)
    (hqm : ∀ j∈T,∀ i∈C j,q j i≤m j i) :
    (∑ j∈T,∑ i∈C j,m j i*bitEntropy (q j i/m j i))≤
      (∑ j∈T,(∑ i∈C j,m j i)*bitEntropy ((∑ i∈C j,q j i)/(∑ i∈C j,m j i))) :=
  sum_le_sum (fun j hj => entropy_refining_binary (C j) (m j) (q j) (hm j hj) (hq j hj) (hqm j hj))

end
end FranklV10MaskedTelescoping
#print axioms FranklV10MaskedTelescoping.entropy_binary_history
#print axioms FranklV10MaskedTelescoping.sum_entropy_refining
