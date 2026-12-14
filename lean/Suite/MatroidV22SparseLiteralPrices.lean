import Suite.MatroidV22SparseLiteralNoExtension
import Suite.MatroidV10SparseCheaperSlots

open scoped BigOperators
namespace MatroidBounds
noncomputable section
attribute [local instance] Classical.propDecidable
variable {E C B : Type} [Fintype E] [Fintype C] [Fintype B]
  [DecidableEq E] [DecidableEq C] [DecidableEq B] [Nonempty C]

def sparseOrdinaryFiber (part : C→E→B) (ordinary : C×B→Prop) (c : C) (e : E) : Finset E :=
  if ordinary (c,part c e) then Finset.univ.filter (fun a => part c a=part c e) else ∅

def sparsePricePressure (part : C→E→B) (ordinary : C×B→Prop) (x : E→ℝ)
    (p : E→E→Prop) (e : E) : ℝ :=
  ∑ c : C,rankLoad x ((sparseOrdinaryFiber part ordinary c e).filter (p e))

theorem sparse_ordinary_fiber_unit
    (r : C→Finset E→ℕ) (part : C→E→B) (loc : C×B→Finset E→ℕ)
    (hR : ∀ c T,r c T=∑ b : B,loc (c,b) (T.filter (fun e => part c e=b)))
    (h0 : ∀ p,loc p ∅=0)
    (ordinary : C×B→Prop)
    (hOrd : ∀ c b,ordinary (c,b) → ∀ T,(∀ e∈T,part c e=b) → loc (c,b) T≤1)
    (x : E→ℝ) (hX : ∀ c T,rankLoad x T≤r c T) (c : C) (e : E) :
    rankLoad x (sparseOrdinaryFiber part ordinary c e)≤1 := by
  classical
  by_cases ho : ordinary (c,part c e)
  · let W := (Finset.univ : Finset E).filter (fun a => part c a=part c e)
    have hP : ∀ a∈W,part c a=part c e := fun a ha => (Finset.mem_filter.mp ha).2
    have hEq := direct_sum_same_part_rank (part c) (fun b => loc (c,b)) (r c) (hR c)
      (fun b => h0 (c,b)) W (part c e) hP
    have hh := hX c W
    rw [hEq] at hh
    have hCap : rankLoad x W≤1 := hh.trans (by exact_mod_cast hOrd c _ ho W hP)
    simpa only [sparseOrdinaryFiber,if_pos ho] using hCap
  · simp [sparseOrdinaryFiber,ho,rankLoad]

/-- Exact Sparse Eq. (4): genuine original cheap ordinary mass, counting
multiplicity, reduces the contracted equal-price family budget. -/
theorem sparse_literal_equal_family_cheaper_bound
    (r : C→Finset E→ℕ) (hr : FiniteRankAxioms r)
    (part : C→E→B) (loc : C×B→Finset E→ℕ)
    (hR : ∀ c T,r c T=∑ b : B,loc (c,b) (T.filter (fun e => part c e=b)))
    (h0 : ∀ p,loc p ∅=0)
    (hm : ∀ p,∀ ⦃S T⦄,S⊆T → loc p S≤loc p T)
    (ordinary : C×B→Prop)
    (hOrd : ∀ c b,ordinary (c,b) → ∀ T,(∀ e∈T,part c e=b) → loc (c,b) T≤1)
    (x z q : E→ℝ) (hx : ∀ e,0≤x e) (hz : ∀ e,0≤z e ∧ z e≤x e)
    (hX : ∀ c T,rankLoad x T≤r c T)
    (P Q : Finset E)
    (hZ : ∀ c S,(∀ e∈S,finiteContractRank (r c) P {e}=1) →
      rankLoad z S≤finiteContractRank (r c) P S)
    (hOut : ∀ a∈Q,∀ c,finiteContractRank (r c) P {a}=1)
    (e : E) (he : e∈Q) (hPrice : ∀ a∈Q,q a=q e)
    (hMeet : ∀ a∈Q,∃ c,finiteContractRank (r c) P {e,a}≤1) :
    rankLoad z Q≤(Fintype.card C:ℝ)-sparsePricePressure part ordinary x (fun e a => q a<q e) e := by
  classical
  let sl (c : C) := Finset.univ.filter (fun a => finiteContractRank (r c) P {e,a}≤1)
  let ch (c : C) := (sparseOrdinaryFiber part ordinary c e).filter (fun a => q a<q e)
  have hCov (a : E) (ha : a∈Q) : ∃ c,a∈sl c := by
    obtain ⟨c,hc⟩ := hMeet a ha
    exact ⟨c,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hc⟩⟩
  have hD (c : C) : Disjoint (Q∩sl c) (ch c) := Finset.disjoint_left.mpr
    (fun a ha hb => (lt_irrefl _) ((hPrice a (Finset.mem_inter.mp ha).1) ▸ (Finset.mem_filter.mp hb).2))
  have hCap (c : C) : rankLoad z (Q∩sl c)+rankLoad x (ch c)≤1 := by
    by_cases ho : ordinary (c,part c e)
    · have hSub : Q∩sl c⊆Q∩sparseOrdinaryFiber part ordinary c e := by
        intro a ha
        have hQ := (Finset.mem_inter.mp ha).1
        have hP := (Finset.mem_filter.mp (Finset.mem_inter.mp ha).2).2
        have hSame := sparse_parallel_contracted_same_summand r hr part loc hR hm P c e a
          (hOut e he c) (hOut a hQ c) hP
        refine Finset.mem_inter.mpr ⟨hQ,?_⟩
        rw [sparseOrdinaryFiber,if_pos ho]
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hSame.symm⟩
      exact (add_le_add_right
        (Finset.sum_le_sum_of_subset_of_nonneg hSub (fun a _ _ => (hz a).1)) _).trans
        (sparse_cheaper_ordinary_slot_cap Q (sparseOrdinaryFiber part ordinary c e) q x z (q e)
          hx (fun e => (hz e).2) hPrice
          (sparse_ordinary_fiber_unit r part loc hR h0 ordinary hOrd x hX c e))
    · have hC : rankLoad x (ch c)=0 := by simp [ch,sparseOrdinaryFiber,ho,rankLoad]
      rw [hC,add_zero]
      apply sparse_rank_load_retained_class r hr c P z hZ e (hOut e he c)
      intro a ha
      exact ⟨hOut a (Finset.mem_inter.mp ha).1 c,
        (Finset.mem_filter.mp (Finset.mem_inter.mp ha).2).2⟩
  exact sparse_equal_group_mass_le_colors_sub_cheaper Q sl ch x z (fun e => (hz e).1)
    (fun e => (hz e).2) hCov hD hCap

#print axioms sparse_ordinary_fiber_unit
#print axioms sparse_literal_equal_family_cheaper_bound
end
end MatroidBounds
