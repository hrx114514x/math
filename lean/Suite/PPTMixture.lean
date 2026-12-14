import Mathlib.Tactic

namespace PPTMixture

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]

def mix (δ : R) (P D : A) := δ • P + (1-δ) • D

/-- Powers of a map mixed with a common absorbing idempotent (the depolarizing map). -/
theorem mix_power (δ : R) (P D : A) (hPD : P * D = D)
    (hDP : D * P = D) (hDD : D * D = D) (n : ℕ) :
    (mix δ P D)^n = δ^n • P^n + (1-δ^n) • D := by
  have pD (n : ℕ) : P^n * D = D := by
    induction n with
    | zero => simp
    | succ n ih => simp [pow_succ, mul_assoc, hPD, ih]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ (mix δ P D), ih, mix, add_mul]
    simp only [mul_add]
    simp only [smul_mul_smul_comm, pD, hDP, hDD]
    rw [pow_succ δ, pow_succ P, add_assoc, ← add_smul, ← add_smul]
    have h : δ ^ n * (1 - δ) + ((1 - δ ^ n) * δ + (1 - δ ^ n) * (1 - δ)) =
        1 - δ ^ n * δ := by ring
    rw [h]

#print axioms mix_power
end PPTMixture
