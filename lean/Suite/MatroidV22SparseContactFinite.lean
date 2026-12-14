import Suite.MatroidV22PrivateLocalizationResidual
import Suite.MatroidV10SparseInsertionBudget

open scoped BigOperators
namespace MatroidBounds
noncomputable section
attribute [local instance] Classical.propDecidable
variable {E I : Type} [DecidableEq E] [DecidableEq I]

theorem sparse_load_biUnion_le
    (T : Finset I) (V : I→Finset E) (z : E→ℝ) (hz : ∀ e,0≤z e) :
    rankLoad z (T.biUnion V)≤∑ i∈T,rankLoad z (V i) := by
  classical
  induction T using Finset.induction_on with
  | empty => simp [rankLoad]
  | @insert i T hi ih =>
    rw [Finset.biUnion_insert,Finset.sum_insert hi]
    have hD : Disjoint (V i) (T.biUnion V\V i) := Finset.disjoint_left.mpr
      (fun e he hf => (Finset.mem_sdiff.mp hf).2 he)
    rw [show V i∪T.biUnion V=V i∪(T.biUnion V\V i) by ext e; simp]
    unfold rankLoad
    rw [Finset.sum_union hD]
    exact add_le_add_left
      ((Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset (fun e _ _ => hz e)).trans ih) _

variable [Fintype E]
def sparseOrdinaryNeighbors {C B : Type} (part : C→E→B) (ordinary : C×B→Prop) (e : E) : Finset E :=
  @Finset.filter E (fun a => a=e ∨ ∃ c,part c a=part c e ∧ ordinary (c,part c e))
    (fun _ => Classical.propDecidable _) Finset.univ

theorem sparse_mem_ordinary_neighbors {C B : Type} (part : C→E→B) (ordinary : C×B→Prop)
    (a b : E) : a∈sparseOrdinaryNeighbors part ordinary b ↔
      a=b ∨ ∃ c,part c a=part c b ∧ ordinary (c,part c b) := by
  simp only [sparseOrdinaryNeighbors,Finset.mem_filter,Finset.mem_univ,true_and]

theorem sparse_ordinary_neighbors_symm {C B : Type} (part : C→E→B) (ordinary : C×B→Prop)
    (a b : E) : a∈sparseOrdinaryNeighbors part ordinary b ↔ b∈sparseOrdinaryNeighbors part ordinary a := by
  simp only [sparse_mem_ordinary_neighbors]
  constructor <;> intro h <;> rcases h with h|⟨c,h,ho⟩
  · exact Or.inl h.symm
  · exact Or.inr ⟨c,h.symm,by rw [h]; exact ho⟩
  · exact Or.inl h.symm
  · exact Or.inr ⟨c,h.symm,by rw [h]; exact ho⟩

theorem sparse_ordinary_contact_cap {C B : Type}
    [Fintype C] [Nonempty C] [Fintype B] [DecidableEq B]
    (part : C→E→B) (ordinary : C×B→Prop) (loc : C×B→Finset E→ℕ)
    (r : C→Finset E→ℕ) (hr : FiniteRankAxioms r)
    (hR : ∀ c T,r c T=∑ b : B,loc (c,b) (T.filter (fun e => part c e=b)))
    (h0 : ∀ p,loc p ∅=0)
    (hOrd : ∀ c b,ordinary (c,b) → ∀ T,(∀ e∈T,part c e=b) → loc (c,b) T≤1)
    (z : E→ℝ) (hz : ∀ a,0≤z a) (hFeas : ∀ c S,rankLoad z S≤r c S) (e : E) :
    rankLoad z (sparseOrdinaryNeighbors part ordinary e)≤Fintype.card C := by
  classical
  apply private_localization_meeting_capacity r (fun c _ _ h => hr.mono c h)
    hr.submod z hz hFeas e (fun c => hr.singleton c e)
  intro a ha
  have hA := (sparse_mem_ordinary_neighbors part ordinary a e).mp ha
  rcases hA with h|⟨c,h,ho⟩
  · subst a
    exact ⟨Classical.choice inferInstance,by simp [hr.singleton]⟩
  · have hPart : ∀ x∈({e,a}:Finset E),part c x=part c e := by
      intro x hx
      rcases Finset.mem_insert.mp hx with hh|hh
      · simp [hh]
      · rw [Finset.mem_singleton.mp hh,h]
    exact ⟨c,(direct_sum_same_part_rank (part c) (fun b => loc (c,b))
      (r c) (hR c) (fun b => h0 (c,b)) _ (part c e) hPart).trans_le
      (hOrd c _ ho _ hPart)⟩

#print axioms sparse_load_biUnion_le
#print axioms sparse_ordinary_contact_cap
end
end MatroidBounds
