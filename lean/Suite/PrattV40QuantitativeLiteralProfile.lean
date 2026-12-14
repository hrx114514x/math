import Suite.PrattV40QuantitativeLiteralProduct
import Suite.PrattV40QuantitativeBoundedHistory
import Suite.PrattV40QuantitativeActualProfileScales

namespace QuantitativePratt
open scoped BigOperators
open Filter Classical
noncomputable section

def SourceLightBudget {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    (k : ℕ) (b : Pratt.PrattFKLState P) (n A B : ℝ) (x : SmoothHistory P hP k b) : Prop :=
  ((smoothHistoryWord hP k b x).map (fun m : ℕ => Real.log (m:ℝ))).sum ≤ A ∧
  ((smoothHistoryWord hP k b x).map (sourceBandCost n)).sum ≤ B

theorem literal_light_event_finite {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) (h2 : 2 ∈ P)
    (k : ℕ) (b : Pratt.PrattFKLState P) (n A B : ℝ) :
    Set.Finite {x | SourceLightBudget hP k b n A B x} := by
  apply (finite_smoothHistories_bounded_product hP h2 k b ⌊Real.exp A⌋₊).subset
  intro x hx
  have hpos := positive_wordMultiplier (w := smoothHistoryWord hP k b x) (fun m hm =>
    (by norm_num : 0<2).trans_le (smoothHistoryWord_all_ge_two hP h2 k b x m hm))
  have hlo := log_wordMultiplier_eq_sum (w := smoothHistoryWord hP k b x) (fun m hm =>
    (by norm_num : 0<2).trans_le (smoothHistoryWord_all_ge_two hP h2 k b x m hm))
  have h := (Real.exp_le_exp.mpr (hlo.trans_le hx.1))
  rw [Real.exp_log (by exact_mod_cast hpos)] at h
  exact Nat.le_floor h

theorem literal_light_product_profile {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) (h2 : 2 ∈ P)
    (k : ℕ) (b : Pratt.PrattFKLState P) (n A B : ℝ) (hA : A ≤ n^2)
    (x : SmoothHistory P hP k b) (hbudget : SourceLightBudget hP k b n A B x) :
    let Q := P.filter (fun p : ℕ => (p:ℝ) ≤ Real.sqrt (Real.log n))
    let M := Pratt.wordMultiplier (smoothHistoryWord hP k b x)
    M ≠ 0 ∧ Real.log M ≤ A ∧
      (∑ p ∈ M.primeFactors.filter (fun p => p ∉ Q),
        (M.factorization p:ℝ)*Real.log p) ≤ B := by
  intro Q M
  have hw := smoothHistoryWord_all_ge_two hP h2 k b x
  have hpos (m : ℕ) (hm : m ∈ smoothHistoryWord hP k b x) : 0 < m :=
    (by norm_num : 0<2).trans_le (hw m hm)
  have hn : M ≠ 0 := (positive_wordMultiplier hpos).ne'
  have hl : Real.log M ≤ A := (log_wordMultiplier_eq_sum hpos).trans_le hbudget.1
  have hM : (M:ℝ) ≤ Real.exp (n^2) := by
    have h := Real.exp_le_exp.mpr (hl.trans hA)
    rwa [Real.exp_log (by exact_mod_cast Nat.pos_of_ne_zero hn)] at h
  have hsub : ∀ m ∈ smoothHistoryWord hP k b x, m.primeFactors ⊆ P := by
    intro m hm p hp
    have ⟨hpr,hd,_⟩ := Nat.mem_primeFactors.mp hp
    exact smoothHistoryWord_prime_support hP k b x m hm p hpr hd
  have hpM : M.primeFactors ⊆ P := prime_support_wordMultiplier hsub
  refine ⟨hn,hl,?_⟩
  have he : M.primeFactors.filter (fun p => p ∉ Q) =
      M.primeFactors.filter (fun p : ℕ => Real.sqrt (Real.log n) < (p:ℝ)) := by
    ext p
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hp,hq⟩
      refine ⟨hp,lt_of_not_ge ?_⟩
      exact fun hle => hq (Finset.mem_filter.mpr ⟨hpM hp,hle⟩)
    · rintro ⟨hp,hq⟩
      exact ⟨hp,fun hh => (not_le_of_gt hq) (Finset.mem_filter.mp hh).2⟩
  rw [he]
  change highPrimeCost (Real.sqrt (Real.log n)) M ≤ B
  rw [← sourceBandCost_eq_high n M hM]
  exact (band_wordMultiplier_eq_sum P n hpos hsub).trans_le hbudget.2

theorem actual_light_prefix_profiles (eta : ℝ) (heta : 0 < eta) :
    ∀ᶠ n : ℝ in atTop, ∀ P (hP : ∀ p ∈ P, p.Prime) (h2 : 2 ∈ P) k b
      (W : Finset (SmoothHistory P hP k b)),
      (∀ x ∈ W, SourceLightBudget hP k b n (n^2) (eta*n) x) →
      let M := fun x => Pratt.wordMultiplier (smoothHistoryWord hP k b x)
      ((W.image M).card:ℝ) ≤ Real.exp (2*eta*n) ∧
      (∀ x ∈ W, (supportRadical (M x):ℝ) ≤ Real.exp (2*eta*n)) := by
  filter_upwards [qualifying_prefix_profile_exponential eta heta] with n hp
  intro P hP h2 k b W hW M
  let Q := P.filter (fun p : ℕ => (p:ℝ) ≤ Real.sqrt (Real.log n))
  have hq : ∀ p ∈ Q, p.Prime ∧ (p:ℝ) ≤ Real.sqrt (Real.log n) := by
    intro p hp
    exact ⟨hP p (Finset.mem_filter.mp hp).1,(Finset.mem_filter.mp hp).2⟩
  have h := hp Q (W.image M) hq (by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz
    exact literal_light_product_profile hP h2 k b n _ _ le_rfl x (hW x hx))
  exact ⟨h.1,fun x hx => h.2 _ (Finset.mem_image_of_mem M hx)⟩

#print axioms literal_light_event_finite
#print axioms literal_light_product_profile
#print axioms actual_light_prefix_profiles
end
end QuantitativePratt
