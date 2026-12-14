import Suite.FKSSamplingRelativeLinks

namespace FKS
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]

def highRelativePriceSum (ed : E→Finset V) (h : E→ℝ) (τ : ℝ) (s t : Finset E) : ℝ :=
  ∑ i∈taggedMatchingLinks ed (priceHigh h τ s) (priceHigh h τ t),linkRelativePrice h i.1.val i.2.val

theorem isolated_relative_sum_le_low_budget (ed : E→Finset V) (h : E→ℝ) (τ δ : ℝ)
    (s t : Finset E) (hτ : 0<τ) (hδ : 0≤δ) (hH : ∀ e,0≤h e)
    (hne : ∀ e,(ed e).Nonempty)
    (hTest : ∀ e∈priceHigh h τ s,
      (∑ q∈insertionMove ed t {e},h q)≤(∑ q∈t,h q)+δ) :
    letI := Classical.decPred (taggedIsolatedLink ed (priceHigh h τ s) (priceHigh h τ t))
    (∑ i∈(taggedMatchingLinks ed (priceHigh h τ s) (priceHigh h τ t)).filter
      (taggedIsolatedLink ed (priceHigh h τ s) (priceHigh h τ t)),
      linkRelativePrice h i.1.val i.2.val) ≤
      orderedLowBudget ed h τ s t+((priceHigh h τ s).card:ℝ)*δ/τ := by
  classical
  let a := priceHigh h τ s
  let b := priceHigh h τ t
  let P := (taggedMatchingLinks ed a b).filter (taggedIsolatedLink ed a b)
  let w (i : (↥a)×(↥b)) := linkRelativePrice h i.1.val i.2.val
  let A (e : ↥a) : ℝ := (lowInterference ed h τ t e.val+δ)/τ
  let S (e : ↥a) := P.filter (fun i=>i.1=e)
  have hCard (e : ↥a) : (S e).card≤1 := by
    apply Finset.card_le_one.mpr
    intro i hi j hj
    obtain ⟨hiP,hiE⟩ := Finset.mem_filter.mp hi
    obtain ⟨hjP,hjE⟩ := Finset.mem_filter.mp hj
    have H : i.1=j.1 := hiE.trans hjE.symm
    have Hi : blockers ed b i.1.val={i.2.val} := (Finset.mem_filter.mp hiP).2.2
    have Hj : blockers ed b j.1.val={j.2.val} := (Finset.mem_filter.mp hjP).2.2
    rw [H,Hj] at Hi
    exact Prod.ext H (Subtype.ext (Finset.singleton_injective Hi.symm))
  have hNon (e : ↥a) : 0≤A e := by
    unfold A lowInterference
    exact div_nonneg (add_nonneg (Finset.sum_nonneg (fun j _=>hH j)) hδ) hτ.le
  have hSum (e : ↥a) : (∑ i∈S e,w i)≤A e := by
    calc
      _ ≤ ∑ _i∈S e,A e := by
        apply Finset.sum_le_sum
        intro i hi
        obtain ⟨hP,hI⟩ := Finset.mem_filter.mp hi
        have hiso : blockers ed b i.1.val={i.2.val} := (Finset.mem_filter.mp hP).2.2
        have HI := isolated_link_relative_price ed h τ δ t i.1.val i.2.val hτ
          (Finset.mem_filter.mp i.1.property).2 hδ hne hH hiso (hTest _ i.1.property)
        simpa only [A,w,hI] using HI
      _ = ((S e).card:ℝ)*A e := by simp [nsmul_eq_mul]
      _ ≤ _ := by simpa only [one_mul] using
        mul_le_mul_of_nonneg_right (by exact_mod_cast hCard e : ((S e).card:ℝ)≤1) (hNon e)
  have hAll : (∑ e : ↥a,∑ i∈S e,w i)=∑ i∈P,w i := by
    apply Finset.sum_fiberwise_of_maps_to
    intro i _
    exact Finset.mem_univ i.1
  change (∑ i∈P,w i) ≤ _
  rw [← hAll]
  calc
    _ ≤ ∑ e : ↥a,A e := Finset.sum_le_sum (fun e _=>hSum e)
    _ = _ := by
      have HS : (∑ e : ↥a,A e)=∑ e∈a,(lowInterference ed h τ t e+δ)/τ := by
        unfold A
        symm
        exact Finset.sum_subtype a (fun _ => Iff.rfl)
          (fun e => (lowInterference ed h τ t e+δ)/τ)
      rw [HS]
      simp only [add_div,Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,orderedLowBudget]
      ring

theorem high_relative_price_pointwise_bound (ed : E→Finset V) (h : E→ℝ) (τ δ : ℝ)
    (s t : Finset E) (hτ : 0<τ) (hδ : 0≤δ) (hH : ∀ e,0≤h e)
    (hne : ∀ e,(ed e).Nonempty)
    (hTest : ∀ e∈priceHigh h τ s,
      (∑ q∈insertionMove ed t {e},h q)≤(∑ q∈t,h q)+δ) :
    highRelativePriceSum ed h τ s t≤
      nontrivialLinkCount ed (priceHigh h τ s) (priceHigh h τ t)+
      orderedLowBudget ed h τ s t+((priceHigh h τ s).card:ℝ)*δ/τ := by
  classical
  unfold highRelativePriceSum
  rw [← Finset.sum_filter_add_sum_filter_not _
    (taggedIsolatedLink ed (priceHigh h τ s) (priceHigh h τ t))]
  have HA := isolated_relative_sum_le_low_budget ed h τ δ s t hτ hδ hH hne hTest
  have HB := nonisolated_relative_sum_le_count ed h (priceHigh h τ s) (priceHigh h τ t) hH
  linarith only [HA,HB]

#print axioms high_relative_price_pointwise_bound
end
end FKS
