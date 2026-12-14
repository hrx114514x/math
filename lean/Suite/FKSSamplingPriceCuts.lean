import Suite.FKSSamplingTolerantCliques
import Suite.FKSExpectation
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace FKS
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 900000
set_option linter.unusedSectionVars false
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]

def priceCutList (h : E→ℝ) : Finset (Finset E) :=
  insert ∅ (Finset.univ.image (fun e => priceHigh h (h e) Finset.univ))

theorem priceCutList_card (h : E→ℝ) :
    (priceCutList h).card≤Fintype.card E+1 :=
  (Finset.card_insert_le _ _).trans (by
    simpa only [Finset.card_univ] using Nat.add_le_add_right (Finset.card_image_le) 1)

theorem actual_high_cut_mem_list (h : E→ℝ) (τ : ℝ) :
    priceHigh h τ Finset.univ∈priceCutList h := by
  classical
  let H := priceHigh h τ Finset.univ
  by_cases Hn : H.Nonempty
  · obtain ⟨e,he,hm⟩ := Finset.exists_min_image H h Hn
    have Eq : priceHigh h τ Finset.univ=priceHigh h (h e) Finset.univ := by
      ext f
      simp only [priceHigh,Finset.mem_filter,Finset.mem_univ,true_and]
      exact ⟨fun H => hm f (Finset.mem_filter.mpr ⟨Finset.mem_univ _,H⟩),
        fun H => ((Finset.mem_filter.mp he).2).trans H⟩
    rw [Eq]
    exact Finset.mem_insert.mpr (Or.inr (Finset.mem_image_of_mem _ (Finset.mem_univ e)))
  · have H0 : priceHigh h τ Finset.univ=∅ := Finset.not_nonempty_iff_eq_empty.mp Hn
    rw [H0]
    exact Finset.mem_insert_self _ _

def high_low_price_kernel (ed : E→Finset V) (h : E→ℝ) (τ : ℝ) (e f : E) : ℝ :=
  if τ≤h e ∧ h f<τ ∧ ¬Disjoint (ed e) (ed f) then h f/τ else 0

theorem high_low_sample_exact (ed : E→Finset V) (h : E→ℝ) (τ : ℝ) (s t : Finset E) :
    (∑ e∈priceHigh h τ s, lowInterference ed h τ t e/τ) =
      ∑ e∈s,∑ f∈t,high_low_price_kernel ed h τ e f := by
  classical
  rw [priceHigh,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro e he
  by_cases H : τ≤h e
  · simp only [if_pos H,high_low_price_kernel,H,true_and]
    unfold lowInterference blockers priceLow
    rw [Finset.sum_div,Finset.filter_filter,Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro f hf
    by_cases Hdis : Disjoint (ed e) (ed f) <;> simp [Hdis,disjoint_comm]
  · simp [high_low_price_kernel,H]

/-- Exact loss expectation for the literal finite threshold projections,
    before any intervention on exceptionally priced samples. -/
theorem high_low_loss_exact (ed : E→Finset V) (h : E→ℝ) (τ : ℝ) (p : Finset E→ℝ) :
    (∑ s,∑ t,p s*p t*(∑ e∈priceHigh h τ s,lowInterference ed h τ t e/τ)) =
      ∑ e,∑ f,marginal p e*marginal p f*high_low_price_kernel ed h τ e f := by
  simp_rw [high_low_sample_exact]
  exact expected_independent_links p p (high_low_price_kernel ed h τ)

theorem price_tail_coefficient_bound {a b p : ℝ}
    (hb : 0<b) (hba : b≤a) (hp : 0≤p) (hp' : p≤1/2) :
    p/(1-p)*b^p*(1-(b/a)^(1-p)) ≤ 2*p*b^p*((a-b)/a) := by
  have ha : 0<a := hb.trans_le hba
  have hR : 0<b/a := div_pos hb ha
  have hR1 : b/a≤1 := (div_le_iff₀ ha).mpr (by simpa using hba)
  have HR : b/a≤(b/a)^(1-p) := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hR hR1
      (show 1-p≤1 by linarith only [hp])
  have hc : 0<1-p := by linarith only [hp']
  have hpC : p/(1-p)≤2*p := by
    apply (div_le_iff₀ hc).mpr
    have H := mul_le_mul_of_nonneg_left (show (1:ℝ)≤2*(1-p) by linarith only [hp']) hp
    nlinarith only [H]
  have hN : 0≤b^p := Real.rpow_nonneg hb.le _
  have hl : 1-(b/a)^(1-p)≤(a-b)/a := by
    rw [sub_div,div_self ha.ne']
    linarith only [HR]
  have hRhs : 0≤(a-b)/a := div_nonneg (sub_nonneg.mpr hba) ha.le
  calc
    _ ≤ p/(1-p)*b^p*((a-b)/a) := mul_le_mul_of_nonneg_left hl
      (mul_nonneg (div_nonneg hp hc.le) hN)
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hpC hN) hRhs

#print axioms actual_high_cut_mem_list
#print axioms high_low_loss_exact
#print axioms price_tail_coefficient_bound
end
end FKS
