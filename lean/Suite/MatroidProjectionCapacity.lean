import Suite.MatroidTightExceptionBudget
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

namespace MatroidBounds
open scoped BigOperators
variable {E C D : Type} [DecidableEq E]

/-- Eq. (5), keeping the shared pivot weight exact rather than counting
    it once per matroid closure. -/
theorem exceptional_closure_union [Fintype C] (x : E → ℝ) (hx : ∀ e, 0 ≤ x e)
    (J : Finset E) (cover : C → Finset E)
    (hJ : ∀ c, J ⊆ cover c)
    (hload : ∀ c, rankLoad x (cover c) ≤ J.card) :
    rankLoad x ((Finset.univ : Finset C).biUnion cover) ≤
      (Fintype.card C : ℝ)*J.card-((Fintype.card C : ℝ)-1)*rankLoad x J := by
  classical
  let R (c : C) := cover c \ J
  have hsub : ((Finset.univ : Finset C).biUnion cover) ⊆
      J ∪ (Finset.univ : Finset C).biUnion R := by
    intro e he
    obtain ⟨c,_,hc⟩ := Finset.mem_biUnion.mp he
    by_cases h : e ∈ J
    · exact Finset.mem_union_left _ h
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨c,Finset.mem_univ c,Finset.mem_sdiff.mpr ⟨hc,h⟩⟩)
  have hR (c : C) : rankLoad x (R c) ≤ J.card-rankLoad x J := by
    have hh : rankLoad x (R c) + rankLoad x J = rankLoad x (cover c) := by
      unfold rankLoad
      exact Finset.sum_sdiff (hJ c)
    linarith only [hh,hload c]
  calc
    _ ≤ rankLoad x (J ∪ (Finset.univ : Finset C).biUnion R) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun e _ _ => hx e)
    _ ≤ rankLoad x J + (∑ c : C, rankLoad x (R c)) :=
      (rank_load_union_le x hx _ _).trans (add_le_add_left (rank_load_biUnion_le x hx _ _) _)
    _ ≤ rankLoad x J + (∑ _c : C, ((J.card : ℝ)-rankLoad x J)) :=
      add_le_add_left (Finset.sum_le_sum (fun c _ => hR c)) _
    _ = _ := by simp only [Finset.sum_const,nsmul_eq_mul,Finset.card_univ]; ring

/-- From unit marginal rank in the contraction by A, the union of all
    projected classes raises rank by at most the number of classes. -/
theorem contracted_slot_rank (r : Finset E → ℕ) (A : Finset E)
    (hmono : ∀ ⦃X Y⦄, X ⊆ Y → r X ≤ r Y)
    (hsubmod : ∀ X Y, r (X ∪ Y) + r (X ∩ Y) ≤ r X + r Y)
    (S : Finset D) (slot : D → Finset E)
    (hunit : ∀ d ∈ S, r (A ∪ slot d) ≤ r A + 1) :
    r (A ∪ S.biUnion slot) ≤ r A + S.card := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert d S hd ih =>
    have hr := ih (fun j h => hunit j (Finset.mem_insert_of_mem h))
    let U := A ∪ S.biUnion slot
    let V := A ∪ slot d
    have hm : r A ≤ r (U ∩ V) := hmono (by
      intro e he
      exact Finset.mem_inter.mpr ⟨Finset.mem_union_left _ he,Finset.mem_union_left _ he⟩)
    have hs := hsubmod U V
    have hOne : r V ≤ r A+1 := hunit d (Finset.mem_insert_self _ _)
    rw [Finset.biUnion_insert, Finset.card_insert_of_not_mem hd]
    have hEq : A ∪ (slot d ∪ S.biUnion slot) = U ∪ V := by
      ext e
      simp only [U,V,Finset.mem_union]
      tauto
    rw [hEq]
    change r U ≤ r A + S.card at hr
    omega

/-- The exact sum of outside overloads in one contracted color is bounded
    by its closure slack. S may be the selected family of overloaded
    slots; no global aggregate rank bound is supplied as a premise. -/
theorem projected_overload_clip (x : E → ℝ) (r : Finset E → ℕ)
    (hx : ∀ X, rankLoad x X ≤ r X)
    (hmono : ∀ ⦃X Y⦄, X ⊆ Y → r X ≤ r Y)
    (hsubmod : ∀ X Y, r (X ∪ Y) + r (X ∩ Y) ≤ r X + r Y)
    (A : Finset E) (S : Finset D) (slot : D → Finset E)
    (hunit : ∀ d ∈ S, r (A ∪ slot d) ≤ r A + 1)
    (hdA : ∀ d ∈ S, Disjoint A (slot d))
    (hdis : Set.PairwiseDisjoint (↑S : Set D) slot) :
    (∑ d ∈ S, (rankLoad x (slot d)-1)) ≤ (r A : ℝ)-rankLoad x A := by
  classical
  let U := S.biUnion slot
  have hAU : Disjoint A U := by
    apply Finset.disjoint_left.mpr
    intro e hea heu
    obtain ⟨d,hd,he⟩ := Finset.mem_biUnion.mp heu
    exact Finset.disjoint_left.mp (hdA d hd) hea he
  have hmass : rankLoad x (A ∪ U) = rankLoad x A + ∑ d ∈ S,rankLoad x (slot d) := by
    unfold rankLoad
    rw [Finset.sum_union hAU]
    change (∑ e ∈ A, x e) + (∑ e ∈ S.biUnion slot, x e) = _
    rw [Finset.sum_biUnion hdis]
  have hnat := contracted_slot_rank r A hmono hsubmod S slot hunit
  have hrank : (r (A ∪ U) : ℝ) ≤ (r A : ℝ)+(S.card : ℝ) := by exact_mod_cast hnat
  have hfeas := hx (A ∪ U)
  rw [Finset.sum_sub_distrib]
  simp only [Finset.sum_const, nsmul_eq_mul,mul_one]
  linarith only [hmass,hrank,hfeas]

#print axioms exceptional_closure_union
#print axioms contracted_slot_rank
#print axioms projected_overload_clip
end MatroidBounds
