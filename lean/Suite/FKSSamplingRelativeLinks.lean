import Suite.FKSSamplingNontrivialWitness
import Suite.FKSSamplingThresholdGap

namespace FKS
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]

def linkRelativePrice (h : E→ℝ) (e f : E) : ℝ :=
  if h f<h e then (h e-h f)/h e else 0

theorem link_relative_price_bounds (h : E→ℝ) (e f : E) (hf : 0≤h f) :
    0≤linkRelativePrice h e f ∧ linkRelativePrice h e f≤1 := by
  unfold linkRelativePrice
  split
  · rename_i H
    have hE : 0<h e := hf.trans_lt H
    exact ⟨div_nonneg (sub_nonneg.mpr H.le) hE.le,
      (div_le_iff₀ hE).mpr (by linarith only [hf])⟩
  · constructor <;> norm_num

theorem isolated_link_relative_price (ed : E→Finset V) (h : E→ℝ) (τ δ : ℝ)
    (t : Finset E) (e f : E) (hτ : 0<τ) (he : τ≤h e) (hδ : 0≤δ)
    (hne : ∀ j,(ed j).Nonempty) (hH : ∀ j,0≤h j)
    (hB : blockers ed (priceHigh h τ t) e={f})
    (hTest : (∑ j∈insertionMove ed t {e},h j)≤(∑ j∈t,h j)+δ) :
    linkRelativePrice h e f≤(lowInterference ed h τ t e+δ)/τ := by
  have hNon : 0≤lowInterference ed h τ t e+δ :=
    add_nonneg (Finset.sum_nonneg (fun j _=>hH j)) hδ
  unfold linkRelativePrice
  by_cases H : h f<h e
  · rw [if_pos H]
    have HI := approximate_insertion_loss_bound ed h t {e} hne δ hTest
    simp only [Finset.sum_singleton,Finset.singleton_biUnion] at HI
    have HB := weight_blockers_high_low ed h τ t e
    unfold loss at HB
    rw [hB,Finset.sum_singleton] at HB
    have hP : h e-h f≤lowInterference ed h τ t e+δ := by linarith only [HI,HB]
    calc
      _ ≤ (lowInterference ed h τ t e+δ)/h e := div_le_div_of_nonneg_right hP (hτ.trans_le he).le
      _ ≤ _ := div_le_div_of_nonneg_left hNon hτ he
  · rw [if_neg H]
    exact div_nonneg hNon hτ.le

def taggedIsolatedLink (ed : E→Finset V) (a b : Finset E) (i : (↥a)×(↥b)) : Prop :=
  blockers ed a i.2.val={i.1.val} ∧ blockers ed b i.1.val={i.2.val}

theorem nonisolated_relative_sum_le_count (ed : E→Finset V) (h : E→ℝ) (a b : Finset E)
    (hH : ∀ f,0≤h f) :
    letI := Classical.decPred (taggedIsolatedLink ed a b)
    (∑ i∈(taggedMatchingLinks ed a b).filter (fun i=>¬taggedIsolatedLink ed a b i),
      linkRelativePrice h i.1.val i.2.val)≤nontrivialLinkCount ed a b := by
  classical
  let C := (listedMatchingComponents ed a b).filter
    (fun C=>3≤(actualComponentVertices ed a b C).card)
  let U := (taggedMatchingLinks ed a b).filter (fun i=>¬taggedIsolatedLink ed a b i)
  have hSub : U⊆C.biUnion (actualComponentLinks ed a b) := by
    intro i hi
    obtain ⟨hiL,hiI⟩ := Finset.mem_filter.mp hi
    have hl : (ed i.1.val∩ed i.2.val).Nonempty := (Finset.mem_filter.mp hiL).2
    rcases selected_link_classification_exact ed a b i.1.val i.2.val
      i.1.property i.2.property (Finset.not_disjoint_iff_nonempty_inter.mpr hl) with H|H
    · exact (hiI H).elim
    · obtain ⟨q,hq,hI⟩ := H
      exact Finset.mem_biUnion.mpr ⟨q,hq,hI⟩
  have hCard : U.card≤∑ q∈C,(actualComponentLinks ed a b q).card :=
    (Finset.card_le_card hSub).trans Finset.card_biUnion_le
  change (∑ i∈U,linkRelativePrice h i.1.val i.2.val)≤∑ q∈C,((actualComponentLinks ed a b q).card:ℝ)
  calc
    _ ≤ ∑ _i∈U,(1:ℝ) := Finset.sum_le_sum (fun i _=>(link_relative_price_bounds h _ _ (hH _)).2)
    _ = (U.card:ℝ) := by simp
    _ ≤ _ := by exact_mod_cast hCard

#print axioms isolated_link_relative_price
#print axioms nonisolated_relative_sum_le_count
end
end FKS
