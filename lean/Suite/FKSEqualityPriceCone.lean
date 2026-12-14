import Suite.FKSEqualityGroupKey
import Suite.FKSEqualityRestoreGroups

namespace FKS
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 750000
set_option linter.unusedSectionVars false
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]

def SupportsDiscount (ed : E → Finset V) (x w : E → ℝ) : Prop :=
  ∀ m, Matching ed m → matchingScore w m ≤ objective w (edgeMass ed x)

def HasSaturatedPrices (ed : E → Finset V) (x w : E → ℝ) : Prop :=
  (∀ e, 0 ≤ w e) ∧
  ∀ e, 0 < w e → ∃ S : Finset E, e∈S ∧ (∀ f∈S, 0 < w f) ∧ IsSaturatedGroup ed x w S

theorem saturated_price_compare (ed : E → Finset V) (x w : E → ℝ)
    (he : ∀ e, (ed e).Nonempty) (hw : HasSaturatedPrices ed x w) (p q : E → ℝ)
    (hsum : ∀ S, IsSaturatedGroup ed x w S → (∑ e∈S,p e) ≤ ∑ e∈S,q e) :
    objective w p ≤ objective w q := by
  classical
  let W := (Finset.univ : Finset E).filter (fun e => 0 < w e)
  let key := closedNeighbors ed
  let G := W.image key
  have Ho (a : E → ℝ) : objective w a = ∑ e∈W,w e*a e := by
    unfold objective W
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro e _
    by_cases hp : 0 < w e
    · simp only [if_pos hp]
    · simp only [if_neg hp,le_antisymm (le_of_not_gt hp) (hw.1 e),zero_mul,ite_self]
  have hM (e : E) (h : e∈W) : key e∈G := Finset.mem_image_of_mem key h
  rw [Ho p,Ho q,← Finset.sum_fiberwise_of_maps_to hM (fun e => w e*p e),
    ← Finset.sum_fiberwise_of_maps_to hM (fun e => w e*q e)]
  apply Finset.sum_le_sum
  intro S hS
  obtain ⟨e,heW,hK⟩ := Finset.mem_image.mp hS
  have hePos : 0 < w e := (Finset.mem_filter.mp heW).2
  obtain ⟨T,heT,hTP,hT⟩ := hw.2 e hePos
  have hEq : T=S := (saturated_group_eq_neighborhood ed x w T hT e heT).symm.trans hK
  subst T
  have hF : W.filter (fun j => key j=S)=S := by
    ext f
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨_,hf⟩
      rw [← hf]
      have h := he f
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,Finset.not_disjoint_iff_nonempty_inter.mpr
        (by simpa only [Finset.inter_self] using h)⟩
    · intro hf
      exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,hTP f hf⟩,
        saturated_group_eq_neighborhood ed x w S hT f hf⟩
  rw [hF]
  have Hw (a : E → ℝ) : (∑ j∈S,w j*a j)=w e*(∑ j∈S,a j) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    rw [saturated_group_price_eq ed x w S hT j hj e heT]
  rw [Hw p,Hw q]
  exact mul_le_mul_of_nonneg_left (hsum S hT) hePos.le

theorem saturated_group_indicator_sum (S m : Finset E) :
    (∑ e∈S, indicatorReal m e) = ((m∩S).card:ℝ) := by
  classical
  have H : S.filter (fun e => e∈m)=m∩S := by ext e; simp [and_comm]
  simp only [indicatorReal]
  rw [← Finset.sum_filter,H,Finset.card_eq_sum_ones,Nat.cast_sum]
  simp only [Nat.cast_one]

/-- Necessity and sufficiency of all supporting prices at the given
    positive-discount vector. This is a normal-cone characterization. -/
theorem supportsDiscount_iff_saturated_prices (ed : E → Finset V) (x w : E → ℝ)
    (he : ∀ e, (ed e).Nonempty) (hf : Feasible ed x) (hx : ∀ e, 0 < x e) :
    SupportsDiscount ed x w ↔ HasSaturatedPrices ed x w := by
  constructor
  · intro hw
    let M := objective w (edgeMass ed x)
    have hz : x∈optimalFracFace ed w M := ⟨hf,adjustedPrice_eval ed w x⟩
    exact ⟨supporting_price_nonnegative ed x w M he hx hw hz,
      supporting_price_positive_groups ed x w M he hx hw hz⟩
  · intro hw m hm
    rw [← objective_indicator]
    apply saturated_price_compare ed x w he hw (indicatorReal m) (edgeMass ed x)
    intro S hS
    rw [saturated_group_mass ed x w S hS,saturated_group_indicator_sum]
    exact_mod_cast (saturated_group_finite_matching_cap ed x w S hS m hm)

#print axioms saturated_price_compare
#print axioms supportsDiscount_iff_saturated_prices
end
end FKS
