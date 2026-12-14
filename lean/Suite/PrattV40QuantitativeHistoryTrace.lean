import Suite.PrattV40QuantitativeHistoryLaw
import Mathlib.Data.Nat.Factorization.Basic

namespace QuantitativePratt
open scoped BigOperators
noncomputable section

def smoothHistoryStates {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) :
    (n : ℕ) → (b : Pratt.PrattFKLState P) → SmoothHistory P hP n b → List (Pratt.PrattFKLState P)
  | 0, b, _ => [b]
  | n+1, b, t => b :: smoothHistoryStates hP n (smoothChoiceNext t.1) t.2

def smoothHistoryEndpoint {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) :
    (n : ℕ) → (b : Pratt.PrattFKLState P) → SmoothHistory P hP n b → Pratt.PrattFKLState P
  | 0, b, _ => b
  | n+1, _, t => smoothHistoryEndpoint hP n (smoothChoiceNext t.1) t.2

theorem smoothHistoryStates_head {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    (n : ℕ) (b : Pratt.PrattFKLState P) (t : SmoothHistory P hP n b) :
    (smoothHistoryStates hP n b t).head? = some b := by cases n <;> rfl

theorem smoothChoice_actual_step {P : Finset ℕ} {hP : ∀ p ∈ P, p.Prime}
    {b : Pratt.PrattFKLState P} (t : SmoothChoice P hP b) :
    Pratt.prattFKLRowMatch P b (smoothChoiceNext t) (smoothChoiceMultiplier t) :=
  (Pratt.pratt_fkl_row_fiber_mem P hP b _ _).1 t.2.property

theorem smoothHistory_actualTrace {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    (n : ℕ) (b : Pratt.PrattFKLState P) (t : SmoothHistory P hP n b) :
    ActualFKLTrace P (smoothHistoryWord hP n b t) (smoothHistoryEndpoint hP n b t)
      (smoothHistoryStates hP n b t) := by
  induction n generalizing b with
  | zero => exact ActualFKLTrace.nil b
  | succ n ih =>
    let a := smoothChoiceNext t.1
    have hh := smoothHistoryStates_head hP n a t.2
    have ht := ih a t.2
    change ActualFKLTrace P (smoothChoiceMultiplier t.1 :: smoothHistoryWord hP n a t.2)
      (smoothHistoryEndpoint hP n a t.2) (b :: smoothHistoryStates hP n a t.2)
    cases hS : smoothHistoryStates hP n a t.2 with
    | nil => simp [hS] at hh
    | cons u tail =>
      rw [hS] at hh ht
      have hu : u = a := by simpa using hh
      subst u
      exact ActualFKLTrace.cons _ _ _ (smoothChoice_actual_step t.1) ht

/-- The actual stochastic history constructed from normalized rows
is precisely an admissible affine trace after taking residue digits. -/
theorem smoothHistory_normalizedTrace {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    (n : ℕ) (b : Pratt.PrattFKLState P) (t : SmoothHistory P hP n b) :
    NormalizedTrace P (smoothHistoryWord hP n b t) (normalizedFKLState (smoothHistoryEndpoint hP n b t))
      ((smoothHistoryStates hP n b t).map normalizedFKLState) :=
  actualFKLTrace_normalized hP (smoothHistory_actualTrace hP n b t)

theorem smoothChoice_multiplier_ge_two {P : Finset ℕ} {hP : ∀ p ∈ P, p.Prime}
    (h2 : 2 ∈ P) {b : Pratt.PrattFKLState P} (u : SmoothChoice P hP b) :
    2 ≤ smoothChoiceMultiplier u := by
  have hd := (actual_smooth_multiplier_support hP b u.1 ⟨2,h2⟩).1
    (Pratt.pratt_fkl_two_in_support P hP h2 b)
  apply Nat.le_of_dvd _ hd
  unfold actualSmoothMultiplier
  exact Finset.prod_pos (fun p _ => Nat.pow_pos (hP p.val.val p.val.property).pos)

theorem smoothChoice_multiplier_prime_support {P : Finset ℕ} {hP : ∀ p ∈ P, p.Prime}
    {b : Pratt.PrattFKLState P} (u : SmoothChoice P hP b) (p : ℕ) (hp : p.Prime)
    (hd : p ∣ smoothChoiceMultiplier u) : p ∈ P := by
  unfold smoothChoiceMultiplier actualSmoothMultiplier at hd
  obtain ⟨q,_,hq⟩ := (hp.prime.dvd_finset_prod_iff _).mp hd
  have he := Nat.prime_eq_prime_of_dvd_pow hp (hP q.val.val q.val.property) hq
  exact he.symm ▸ q.val.property

/-- The exponent-vector parameterization of the actual multiplier is
injective, so history normalization does not count the same multiplier twice. -/
theorem actual_smooth_multiplier_factorization {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    (b : Pratt.PrattFKLState P) (e : Pratt.prattFKLRowSupport b → ℕ)
    (p : Pratt.prattFKLRowSupport b) :
    (actualSmoothMultiplier b e).factorization p.val.val = e p+1 := by
  classical
  unfold actualSmoothMultiplier
  rw [Nat.factorization_prod (fun i _ => pow_ne_zero _ (hP i.val.val i.val.property).ne_zero),
    Finsupp.finset_sum_apply]
  rw [Finset.sum_eq_single p]
  · rw [(hP p.val.val p.val.property).factorization_pow,Finsupp.single_eq_same]
  · intro q _ hqp
    have h : q.val.val ≠ p.val.val := fun he => hqp (Subtype.ext (Subtype.ext he))
    rw [(hP q.val.val q.val.property).factorization_pow,Finsupp.single_eq_of_ne h]
  · simp

theorem actual_smooth_multiplier_injective {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    (b : Pratt.PrattFKLState P) : Function.Injective (actualSmoothMultiplier b) := by
  intro e f h
  funext p
  have hf := congrArg (fun m : ℕ => m.factorization p.val.val) h
  change (actualSmoothMultiplier b e).factorization p.val.val =
    (actualSmoothMultiplier b f).factorization p.val.val at hf
  rw [actual_smooth_multiplier_factorization hP,actual_smooth_multiplier_factorization hP] at hf
  omega

theorem actual_smoothChoice_multiplier_next_injective {P : Finset ℕ} {hP : ∀ p ∈ P, p.Prime}
    {b : Pratt.PrattFKLState P} :
    Function.Injective (fun u : SmoothChoice P hP b => (smoothChoiceMultiplier u,smoothChoiceNext u)) := by
  intro u v h
  cases u with
  | mk e a =>
    cases v with
    | mk f b' =>
      have hei : e = f := actual_smooth_multiplier_injective hP b (congrArg Prod.fst h)
      subst f
      have hb : a = b' := Subtype.ext (congrArg Prod.snd h)
      subst b'
      rfl

#print axioms actual_smooth_multiplier_injective
#print axioms actual_smoothChoice_multiplier_next_injective

#print axioms smoothHistory_actualTrace
#print axioms smoothHistory_normalizedTrace
#print axioms smoothChoice_multiplier_ge_two
#print axioms smoothChoice_multiplier_prime_support
end
end QuantitativePratt
