import Suite.MatroidV10PrivateHeavyBudget
import Mathlib.Algebra.Order.BigOperators.Group.Finset

open scoped BigOperators
namespace MatroidBounds
noncomputable section
variable {E B : Type} [DecidableEq E] [DecidableEq B]

/-- Slot outside the anchor: Cauchy on at most d nonempty or empty
buckets charges the positive squared overlap to distinct labels in a
common bucket. This is the local inequality of private slots §3. -/
theorem private_anchor_slot_bucket_bound
    (T : Finset E) (Bset : Finset B) (β : E → B)
    (hMap : ∀ e∈T,β e∈Bset)
    (x : E → ℝ) (d : ℝ) (hd : 0<d) (hc : (Bset.card:ℝ)≤d) :
    (rankLoad x T)^2/d - (∑ e∈T,(x e)^2) ≤
      ∑ e∈T, ∑ f∈T.erase e, if β e=β f then x e*x f else 0 := by
  classical
  let fiber (b : B) := T.filter (fun e => β e=b)
  let mass (b : B) := rankLoad x (fiber b)
  have hVol : rankLoad x T=∑ b∈Bset,mass b := by
    unfold rankLoad mass fiber
    exact (Finset.sum_fiberwise_of_maps_to hMap x).symm
  have hCS : (rankLoad x T)^2/d ≤ ∑ b∈Bset,(mass b)^2 := by
    apply (div_le_iff₀ hd).mpr
    rw [hVol]
    have h : (∑ b∈Bset,mass b)^2≤(Bset.card:ℝ)*(∑ b∈Bset,(mass b)^2) := by
      simpa using Finset.sum_mul_sq_le_sq_mul_sq Bset (fun _ => (1:ℝ)) mass
    have hNon : 0 ≤ ∑ b ∈ Bset,(mass b)^2 := Finset.sum_nonneg (fun b _ => sq_nonneg (mass b))
    exact h.trans (by rw [mul_comm (∑ b ∈ Bset,(mass b)^2) d]; exact mul_le_mul_of_nonneg_right hc hNon)
  have hExpand (b : B) :
      (mass b)^2= ∑ e∈fiber b, ((x e)^2+∑ f∈T.erase e,if β e=β f then x e*x f else 0) := by
    unfold mass rankLoad
    rw [pow_two,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro e he
    have hb := (Finset.mem_filter.mp he).2
    rw [Finset.mul_sum,← Finset.sum_erase_add _ _ he,pow_two,add_comm]
    congr 1
    have hFilt : (fiber b).erase e=(T.erase e).filter (fun f => β e=β f) := by
      ext f
      simp only [fiber,Finset.mem_filter,Finset.mem_erase]
      rw [hb]
      constructor
      · rintro ⟨hne,hf,hfb⟩
        exact ⟨⟨hne,hf⟩,hfb.symm⟩
      · rintro ⟨⟨hne,hf⟩,hfb⟩
        exact ⟨hne,hf,hfb.symm⟩
    rw [hFilt,Finset.sum_filter]
  have hTotal : (∑ b∈Bset,(mass b)^2) =
      (∑ e∈T,(x e)^2)+(∑ e∈T,∑ f∈T.erase e,if β e=β f then x e*x f else 0) := by
    simp_rw [hExpand]
    calc
      _ = ∑ e ∈ T,((x e)^2+(∑ f∈T.erase e,if β e=β f then x e*x f else 0)) :=
        Finset.sum_fiberwise_of_maps_to hMap (fun e => (x e)^2+
          (∑ f∈T.erase e,if β e=β f then x e*x f else 0))
      _ = _ := Finset.sum_add_distrib
  linarith only [hCS,hTotal]

#print axioms private_anchor_slot_bucket_bound
end
end MatroidBounds
