import Suite.PrattV40QuantitativeMultiSamePrimeLaw
import Suite.PrattV40QuantitativeMultiCrossPrimeLaw
import Suite.PrattV40QuantitativeRealCenteredNatMoments

namespace QuantitativePratt
open Filter Classical
open scoped BigOperators ENNReal
noncomputable section

def sourceActualSolidOffset {P : Finset ℕ} (hP : ∀ p ∈ P,p.Prime)
    (h : ℕ) (b : Pratt.PrattFKLState P) (j : ℕ) (t : SmoothHistory P hP h b) : ℕ :=
  Pratt.wordOffset ((smoothHistoryWord hP h b t).take j)

def sourceFiniteJointMass {Ω : Type*} (G : Finset Ω) (ρ : Ω → ℝ)
    (C D : Ω → ℕ) (p q x y : ℕ) : ℝ :=
  ∑ t ∈ G,ρ t * natResidueHit p x (C t)*natResidueHit q y (D t)

theorem sourceFiniteJointMass_eq_filter {Ω : Type*} (G : Finset Ω) (ρ : Ω → ℝ)
    (C D : Ω → ℕ) (p q x y : ℕ) :
    sourceFiniteJointMass G ρ C D p q x y =
      ∑ t ∈ G.filter (fun t => C t ≡ x [MOD p] ∧ D t ≡ y [MOD q]),ρ t := by
  rw [sourceFiniteJointMass,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro t ht
  by_cases hp : C t ≡ x [MOD p] <;> by_cases hq : D t ≡ y [MOD q] <;>
    simp [natResidueHit,hp,hq]

theorem sourceFiniteJointMass_swap {Ω : Type*} (G : Finset Ω) (ρ : Ω → ℝ)
    (C D : Ω → ℕ) (p q x y : ℕ) :
    sourceFiniteJointMass G ρ C D p q x y = sourceFiniteJointMass G ρ D C q p y x := by
  unfold sourceFiniteJointMass
  apply Finset.sum_congr rfl
  intro t ht
  ring

theorem source_actual_same_prime_any_clock_pair (eta eps : ℝ) (heta : eta < eps) :
    ∀ᶠ n : ℝ in atTop, ∀ (P : Finset ℕ) (hP : ∀ p ∈ P,p.Prime) (h2 : 2 ∈ P)
      (h : ℕ) (b : Pratt.PrattFKLState P) (G : Finset (SmoothHistory P hP h b))
      (j l p x : ℕ) (nk : ℝ) (s : ℕ), 1 ≤ nk → Real.log nk ≤ (5/4)*Real.log n →
      (∀ t ∈ G,SourceMultiContinuationBudget hP h b n eta s t) →
      s ≤ j → s ≤ l → j ≤ h → l ≤ h → j ≠ l →
      p.Prime → p ∉ P → n ≤ (p:ℝ) → (p:ℝ) ≤ 2*nk →
      sourceFiniteJointMass G (fun t => (smoothHistoryWeight hP h b t).toReal)
        (sourceActualSolidOffset hP h b j) (sourceActualSolidOffset hP h b l) p p x x ≤
          2*Real.exp ((-2+4*eps)*Real.log n) := by
  filter_upwards [actual_multi_same_prime_two_times eta eps heta] with n hRaw
  intro P hP h2 h b G j l p x nk s hnk hlog hG hj hl hjh hlh hne hp hpP hpn hpk
  have H (a c : ℕ) (ha : s ≤ a) (hac : a < c) (hc : c ≤ h) :
      sourceFiniteJointMass G (fun t => (smoothHistoryWeight hP h b t).toReal)
        (sourceActualSolidOffset hP h b a) (sourceActualSolidOffset hP h b c) p p x x ≤
          2*Real.exp ((-2+4*eps)*Real.log n) := by
    obtain ⟨m,hm⟩ : ∃ m,h=m+c := ⟨h-c,by omega⟩
    subst h
    rw [sourceFiniteJointMass_eq_filter]
    exact hRaw P hP h2 m c b G a hac p x nk s hnk hlog hG ha hp hpP hpn hpk
  rcases lt_or_gt_of_ne hne with hjl | hlj
  · exact H j l hj hjl hlh
  · rw [sourceFiniteJointMass_swap]
    exact H l j hl hlj hjh

theorem source_actual_cross_prime_any_clock_pair (eta eps : ℝ) (heta : eta < eps) :
    ∀ᶠ n : ℝ in atTop, ∀ (P : Finset ℕ) (hP : ∀ p ∈ P,p.Prime) (h2 : 2 ∈ P)
      (h : ℕ) (b : Pratt.PrattFKLState P) (G : Finset (SmoothHistory P hP h b))
      (j l p q x y : ℕ) (nk : ℝ) (s : ℕ), 1 ≤ nk → Real.log nk ≤ (5/4)*Real.log n →
      (∀ t ∈ G,SourceMultiContinuationBudget hP h b n eta s t) →
      s ≤ j → s ≤ l → j ≤ h → l ≤ h →
      p.Prime → q.Prime → p ≠ q → (p:ℝ) ≤ 2*nk → (q:ℝ) ≤ 2*nk →
      sourceFiniteJointMass G (fun t => (smoothHistoryWeight hP h b t).toReal)
        (sourceActualSolidOffset hP h b j) (sourceActualSolidOffset hP h b l) p q x y ≤
          2*Real.exp (4*eps*Real.log n)/((p:ℝ)*q) := by
  filter_upwards [actual_multi_cross_prime_pointwise eta eps heta] with n hRaw
  intro P hP h2 h b G j l p q x y nk s hnk hlog hG hj hl hjh hlh hp hq hpq hpk hqk
  have H (a c p q x y : ℕ) (ha : s ≤ a) (hac : a ≤ c) (hc : c ≤ h)
      (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) (hpk : (p:ℝ) ≤ 2*nk) (hqk : (q:ℝ) ≤ 2*nk) :
      sourceFiniteJointMass G (fun t => (smoothHistoryWeight hP h b t).toReal)
        (sourceActualSolidOffset hP h b a) (sourceActualSolidOffset hP h b c) p q x y ≤
          2*Real.exp (4*eps*Real.log n)/((p:ℝ)*q) := by
    obtain ⟨m,hm⟩ : ∃ m,h=m+c := ⟨h-c,by omega⟩
    subst h
    rw [sourceFiniteJointMass_eq_filter]
    exact hRaw P hP h2 m c b G a hac p q x y nk s hnk hlog hG ha hp hq hne hpk hqk
  rcases le_or_gt j l with hjl | hlj
  · exact H j l p q x y hj hjl hlh hp hq hpq hpk hqk
  · rw [sourceFiniteJointMass_swap,mul_comm (p:ℝ)]
    exact H l j q p y x hl hlj.le hjh hq hp hpq.symm hqk hpk

#print axioms source_actual_same_prime_any_clock_pair
#print axioms source_actual_cross_prime_any_clock_pair
end
end QuantitativePratt
