import Suite.SamplingDyadic

/-! The executable list representation of mixture has exactly the total
mass and coordinatewise marginals used by the potential contraction. -/

namespace LeanSuite.SamplingThinning
variable {E : Type*}

theorem total_scaled (L : List (Atom E)) (s : ℚ) :
    total (L.map (fun p => (s*p.1,p.2))) = s*(total L) := by
  induction L with
  | nil => simp [total]
  | cons p L ih =>
    simp [total, ih, mul_add]

theorem total_mixLaw (a : Finset E) (t : ℚ) (L : List (Atom E)) :
    total (mixLaw a t L) = t + (1-t) * total L := by
  simp [mixLaw, total, total_scaled]

theorem admissible_mixLaw (valid : Finset E → Prop) (a : Finset E) (t : ℚ)
    (L : List (Atom E)) (ha : valid a) (hL : admissible valid L)
    (ht : 0 ≤ t) (ht' : t ≤ 1) : admissible valid (mixLaw a t L) := by
  intro p hp
  rw [mixLaw, List.mem_cons] at hp
  rcases hp with rfl | hp
  · exact ⟨ht,ha⟩
  · obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
    exact ⟨mul_nonneg (sub_nonneg.mpr ht') (hL q hq).1,(hL q hq).2⟩

variable [DecidableEq E]

theorem marginal_scaled (e : E) (L : List (Atom E)) (s : ℚ) :
    marginal e (L.map (fun p => (s*p.1,p.2))) = s*(marginal e L) := by
  induction L with
  | nil => simp [marginal]
  | cons p L ih =>
    by_cases h : e ∈ p.2 <;> simp [marginal, ih, h, mul_add]

theorem marginal_mixLaw (e : E) (a : Finset E) (t : ℚ) (L : List (Atom E)) :
    marginal e (mixLaw a t L) =
      (1-t) * marginal e L + t * (if e ∈ a then 1 else 0) := by
  rw [mixLaw, marginal, marginal_scaled, add_comm]
  by_cases he : e ∈ a <;> simp [he]

/-- Mixture is a bona fide rational probability distribution after every
accepted update, with the pointwise formula used in the Lean potential. -/
theorem mixLaw_probability (valid : Finset E → Prop) (a : Finset E) (t : ℚ)
    (L : List (Atom E)) (ha : valid a) (hL : admissible valid L)
    (hprob : total L = 1) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    admissible valid (mixLaw a t L) ∧ total (mixLaw a t L) = 1 ∧
    ∀ e, marginal e (mixLaw a t L) =
      (1-t)*marginal e L + t * (if e ∈ a then 1 else 0) := by
  refine ⟨admissible_mixLaw valid a t L ha hL ht ht', ?_, fun e => marginal_mixLaw e a t L⟩
  rw [total_mixLaw, hprob, mul_one]
  ring

/-- Nonnegative masses bounded by one need no more numerator bits than
the common dyadic denominator, up to the bit needed at its endpoint. -/
theorem dyadic_numerator_bound (k : ℕ) (z : ℤ) (q : ℚ)
    (heq : q = (z : ℚ) * (1/2 : ℚ)^k)
    (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1) :
    0 ≤ z ∧ z ≤ (2 : ℤ)^k := by
  have hp : 0 < (1/2 : ℚ)^k := pow_pos (by norm_num) _
  have h₀ : 0 ≤ (z : ℚ) := by
    by_contra! hz
    have hh := mul_neg_of_neg_of_pos hz hp
    rw [← heq] at hh
    exact (not_lt_of_ge hq₀) hh
  have h₁ : (z : ℚ) ≤ (2 : ℚ)^k := by
    by_contra! hz
    have hh := mul_lt_mul_of_pos_right hz hp
    have hpow : (2 : ℚ)^k * (1/2 : ℚ)^k = 1 := by rw [← mul_pow]; norm_num
    rw [hpow, ← heq] at hh
    exact (not_lt_of_ge hq₁) hh
  exact ⟨by exact_mod_cast h₀, by exact_mod_cast h₁⟩

#print axioms mixLaw_probability
#print axioms dyadic_numerator_bound
end LeanSuite.SamplingThinning
