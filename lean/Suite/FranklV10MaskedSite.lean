import Suite.FranklV10MaskedTraceProduct
import Suite.FranklV10MaskedInformation

namespace FranklV10MaskedSite
open Finset FranklV10MaskedConstants FranklV10MaskedConcreteChain FranklV10MaskedCoarsen
open FranklV10MaskedTraceProduct FranklV10MaskedInformation
noncomputable section

local instance historyDecEq (k : ℕ) : DecidableEq (History k) := Classical.decEq _

/-- Explicit entropy contribution of an independent product at one real
site, after jointly disclosing the first and intersection histories. -/
theorem actual_masked_site {U V : Type*} (S : Finset U) (T : Finset V)
    (p : U→ℝ) (q : V→ℝ) (x : U→ℕ→Bool) (y : V→ℕ→Bool) (k : ℕ) :
    let z := fun (w : U×V) j => x w.1 j && y w.2 j
    let obs := fun w : U×V => (trace x k w.1,trace z k w)
    let X := fiberMass S p (trace x k)
    let Q := fiberMass (S.filter (fun w => x w k=true)) p (trace x k)
    let W := fun a : History k => fiberMass T q (fun w => zipHistory k a (trace y k w))
    let M := fun a : History k => fiberMass (T.filter (fun w => y w k=true)) q
      (fun w => zipHistory k a (trace y k w))
    conditionalEntropy (S×ˢT) (fun w => p w.1*q w.2) (fun w => z w k) obs =
      ∑ b : History k × History k, (X b.1*W b.1 b.2)*
        bitEntropy ((Q b.1/X b.1)*(M b.1 b.2/W b.1 b.2)) := by
  dsimp only
  unfold conditionalEntropy
  apply sum_congr rfl
  intro b hb
  obtain ⟨hM,hQ⟩ := traced_joint_masses S T p q x y k b
  rw [hM,hQ,mul_div_mul_comm]

/-- Normalizing two finite independent inputs normalizes their product. -/
theorem product_normalized {U V : Type*} (S : Finset U) (T : Finset V)
    (p : U→ℝ) (q : V→ℝ) (hp : ∑ u∈S,p u=1) (hq : ∑ v∈T,q v=1) :
    ∑ uv∈S×ˢT,p uv.1*q uv.2=1 := by
  rw [Finset.sum_product]
  simp_rw [← mul_sum,hq,mul_one]
  exact hp

/-- The actual weighted refined sum across all sites is bounded by the
entropy of the coordinatewise intersection of independent word laws. -/
theorem actual_masked_history_entropy {U V : Type*} (S : Finset U) (T : Finset V)
    (p : U→ℝ) (q : V→ℝ) (x : U→ℕ→Bool) (y : V→ℕ→Bool) (n : ℕ)
    (hp₀ : ∀ u∈S,0≤p u) (hq₀ : ∀ v∈T,0≤q v) (hp : ∑ u∈S,p u=1) (hq : ∑ v∈T,q v=1) :
    let z := fun (w : U×V) j => x w.1 j && y w.2 j
    let X := fun k => fiberMass S p (trace x k)
    let Q := fun k => fiberMass (S.filter (fun w => x w k=true)) p (trace x k)
    let W := fun k (a : History k) => fiberMass T q (fun w => zipHistory k a (trace y k w))
    let M := fun k (a : History k) => fiberMass (T.filter (fun w => y w k=true)) q
      (fun w => zipHistory k a (trace y k w))
    (∑ k∈range n,∑ b : History k × History k, (X k b.1*W k b.1 b.2)*
        bitEntropy ((Q k b.1/X k b.1)*(M k b.1 b.2/W k b.1 b.2)))≤
      prefixEntropy (S×ˢT) (fun w => p w.1*q w.2) z n := by
  dsimp only
  have hn (w : U×V) (hw : w∈S×ˢT) : 0≤p w.1*q w.2 :=
    mul_nonneg (hp₀ _ (mem_product.mp hw).1) (hq₀ _ (mem_product.mp hw).2)
  have hh := entropy_disclose_prefix (S×ˢT) (fun w => p w.1*q w.2)
    (fun w j => x w.1 j) (fun w j => x w.1 j && y w.2 j) hn (product_normalized S T p q hp hq) n
  have hterm (k : ℕ) := actual_masked_site S T p q x y k
  dsimp only at hterm
  have hobs (w : U×V) (k : ℕ) : trace (fun w : U×V => x w.1) k w=trace x k w.1 := by
    induction k with
    | zero => rfl
    | succ k ih =>
      change (trace (fun w : U×V => x w.1) k w,x w.1 k)=(trace x k w.1,x w.1 k)
      rw [ih]
  simp only [hobs,hterm] at hh
  exact hh

end
end FranklV10MaskedSite
#print axioms FranklV10MaskedSite.actual_masked_history_entropy
