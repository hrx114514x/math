import Suite.MatroidV10SparsePressureAccounting
import Suite.MatroidTightExceptionBudget

namespace MatroidBounds
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 0
attribute [local instance] Classical.propDecidable
variable {E G : Type} [Fintype E] [DecidableEq E] [DecidableEq G]

/-- Literal assigned-group mass bound of exact_sparse §7. A symmetric
    contact relation and genuine neighbor capacities give the
    double-counted bound without assuming a pair-counting oracle. -/
theorem sparse_high_contact_group_mass
    (k : ℝ) (hk : 0<k)
    (A B : Finset E) (adj : E → E → Prop)
    (hSym : ∀ e f,adj e f ↔ adj f e)
    (x z : E → ℝ) (hx : ∀ e,0≤x e) (hz : ∀ e,0≤z e)
    (hN : ∀ e∈A,rankLoad x (Finset.univ.filter (adj e))≤k)
    (hW : rankLoad z A≤k)
    (hContact : ∀ e∈B,3*k/5<rankLoad z (A.filter (adj e))) :
    rankLoad x B≤2*k := by
  classical
  have hLo : (3*k/5)*rankLoad x B≤∑ e ∈ B,x e*rankLoad z (A.filter (adj e)) := by
    unfold rankLoad
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun e he => by
      have hh := mul_le_mul_of_nonneg_left (hContact e he).le (hx e)
      simpa [mul_comm] using hh)
  have hSwap : (∑ e ∈ B,x e*rankLoad z (A.filter (adj e))) =
      ∑ a ∈ A,z a*rankLoad x (B.filter (adj a)) := by
    simp only [rankLoad,Finset.sum_filter,Finset.mul_sum,mul_ite,mul_zero]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro e _
    by_cases h : adj e a
    · rw [if_pos h,if_pos ((hSym e a).mp h),mul_comm]
    · simp only [if_neg h,if_neg (fun hh => h ((hSym e a).mpr hh))]
  have hHi : (∑ a ∈ A,z a*rankLoad x (B.filter (adj a)))≤k*k := by
    have h (a : E) (ha : a∈A) : rankLoad x (B.filter (adj a))≤k :=
      (Finset.sum_le_sum_of_subset_of_nonneg (fun e he =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp he).2⟩)
        (fun e _ _ => hx e)).trans (hN a ha)
    calc
      _ ≤ ∑ a ∈ A,z a*k := Finset.sum_le_sum (fun a ha => mul_le_mul_of_nonneg_left (h a ha) (hz a))
      _ = rankLoad z A*k := (Finset.sum_mul ..).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right hW hk.le
  have hP := hLo.trans (hSwap.trans_le hHi)
  apply le_of_mul_le_mul_left _ (show 0<3*k/5 by positivity)
  nlinarith only [hP,sq_nonneg k]

/-- The per-sample actual uncovered-K budget. Once (4) supplies the
    rank deficit of any unit family meeting K, the entire uncovered
    pressure mass is charged to the family deficits and cheaper labels. -/
theorem sparse_outside_pressure_mass
    (k : ℝ) (hk : 10^10≤k)
    (K U : Finset E) (Gset : Finset G) (Q B : G → Finset E)
    (x z ℓ : E → ℝ) (hx : ∀ e,0≤x e)
    (hK : ∀ e∈K,3*(k/1000)≤ℓ e)
    (hAssign : K\U⊆Gset.biUnion (fun g => Q g∪B g))
    (hMass : ∀ g∈Gset,rankLoad x (Q g∪B g)≤2*k)
    (hQ : ∀ g∈Gset,∀ e∈Q g,rankLoad z (Q g)≤k-ℓ e)
    (hΔ : ∀ g∈Gset,0≤k-1-rankLoad z (Q g)) :
    rankLoad x (K\U) ≤ 1000*(∑ g ∈ Gset,(k-1-rankLoad z (Q g)))+
      ∑ g ∈ Gset,rankLoad x (B g) := by
  classical
  let H := Gset.filter (fun g => (Q g∩K).Nonempty)
  let Δ (g : G) := k-1-rankLoad z (Q g)
  have hSub : K\U⊆(H.biUnion Q)∪(Gset.biUnion B) := by
    intro e he
    obtain ⟨g,hg,hgMem⟩ := Finset.mem_biUnion.mp (hAssign he)
    rcases Finset.mem_union.mp hgMem with hq|hb
    · have hgH : g∈H := Finset.mem_filter.mpr ⟨hg,
        ⟨e,Finset.mem_inter.mpr ⟨hq,(Finset.mem_sdiff.mp he).1⟩⟩⟩
      exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨g,hgH,hq⟩)
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨g,hg,hb⟩)
  have hBig (g : G) (hg : g∈H) : 2*(k/1000)≤Δ g := by
    obtain ⟨hgG,⟨e,he⟩⟩ := Finset.mem_filter.mp hg
    obtain ⟨heQ,heK⟩ := Finset.mem_inter.mp he
    have hq := hQ g hgG e heQ
    have h := hK e heK
    have hk' : (1000:ℝ)≤k := (by norm_num : (1000:ℝ)≤10^10).trans hk
    dsimp [Δ]
    linarith only [hq,h,hk']
  have hBudget (g : G) (hg : g∈H) : rankLoad x (Q g)≤1000*Δ g := by
    have hQMass := (Finset.sum_le_sum_of_subset_of_nonneg (show Q g⊆Q g∪B g from Finset.subset_union_left)
      (fun e _ _ => hx e)).trans (hMass g (Finset.mem_filter.mp hg).1)
    have hBig' := mul_le_mul_of_nonneg_left (hBig g hg) (show (0:ℝ)≤1000 by norm_num)
    exact hQMass.trans (by calc
      2*k = 1000*(2*(k/1000)) := by ring
      _ ≤ _ := hBig')
  have hL : rankLoad x (H.biUnion Q)≤1000*∑ g ∈ Gset,Δ g := by
    have hFirst := (rank_load_biUnion_le x hx H Q).trans (Finset.sum_le_sum (s := H) hBudget)
    rw [← Finset.mul_sum] at hFirst
    exact hFirst.trans (mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun g hg _ => hΔ g hg))
      (by norm_num))
  have hR := rank_load_biUnion_le x hx Gset B
  exact (Finset.sum_le_sum_of_subset_of_nonneg hSub (fun e _ _ => hx e)).trans
    ((rank_load_union_le x hx _ _).trans (add_le_add hL hR))

#print axioms sparse_high_contact_group_mass
#print axioms sparse_outside_pressure_mass
end
end MatroidBounds
