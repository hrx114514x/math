import Suite.SamplingThinning
import Mathlib.Tactic

/-! Exact dyadic implementation and denominator accounting for the finite
mixture step of FKS sampling, §6–7. The oracle obtaining a better matching
is orthogonal to these arithmetic guarantees. -/

namespace LeanSuite.SamplingThinning

def dyadic (k : ℕ) (w : ℚ) : Prop :=
  ∃ z : ℤ, w = (z : ℚ) * (1/2 : ℚ)^k

private theorem powers_cancel (k : ℕ) : (2 : ℚ)^k * (1/2 : ℚ)^k = 1 := by
  rw [← mul_pow]
  norm_num

/-- The first power of one half no larger than b stays at least b/2,
and uses at most B halvings whenever the B-th power is a lower bound. -/
theorem dyadic_bracket_bounded {b : ℚ} (hb : b ≤ 1)
    (B : ℕ) (hB : (1/2 : ℚ)^B ≤ b) :
    ∃ k ≤ B, b/2 ≤ (1/2 : ℚ)^k ∧ (1/2 : ℚ)^k ≤ b := by
  let H : ∃ j : ℕ, (1/2 : ℚ)^j ≤ b := ⟨B,hB⟩
  refine ⟨Nat.find H, Nat.find_min' H hB, ?_, Nat.find_spec H⟩
  cases h : Nat.find H with
  | zero => simp; linarith
  | succ k =>
    have hh : ¬ (1/2 : ℚ)^k ≤ b := Nat.find_min H (by rw [h]; omega)
    rw [pow_succ]
    linarith only [lt_of_not_ge hh]

theorem dyadic_scaled {a b : ℕ} {w : ℚ} (hw : dyadic a w) :
    dyadic (a+b) ((1-(1/2 : ℚ)^b)*w) := by
  obtain ⟨z, rfl⟩ := hw
  refine ⟨((2 : ℤ)^b-1)*z, ?_⟩
  push_cast
  rw [pow_add]
  calc
    _ = (((2 : ℚ)^b-1)*(1/2 : ℚ)^b)*((z : ℚ)*(1/2 : ℚ)^a) := by
        simp only [sub_mul, powers_cancel, one_mul]
    _ = _ := by ring

theorem dyadic_new_atom (a b : ℕ) : dyadic (a+b) ((1/2 : ℚ)^b) := by
  refine ⟨(2 : ℤ)^a, ?_⟩
  push_cast
  rw [pow_add, ← mul_assoc, powers_cancel, one_mul]

variable {E : Type*}

def mixLaw (a : Finset E) (t : ℚ) (L : List (Atom E)) : List (Atom E) :=
  (t,a) :: L.map (fun p => ((1-t)*p.1,p.2))

theorem mixLaw_dyadic (a : Finset E) (i k : ℕ) (L : List (Atom E))
    (h : ∀ p ∈ L, dyadic i p.1) :
    ∀ p ∈ mixLaw a ((1/2 : ℚ)^k) L, dyadic (i+k) p.1 := by
  intro p hp
  rw [mixLaw, List.mem_cons] at hp
  rcases hp with rfl | hp
  · exact dyadic_new_atom i k
  · obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
    exact dyadic_scaled (h q hq)

def seriesLaw (L : List (Atom E)) : List (Finset E × ℕ) → List (Atom E)
  | [] => L
  | (a,k) :: steps => seriesLaw (mixLaw a ((1/2 : ℚ)^k) L) steps

/-- The exact common power-of-two denominator increases additively in the
step exponents, while the atom count increases by just one per step. -/
theorem seriesLaw_size_and_dyadic (L : List (Atom E)) (i : ℕ)
    (h : ∀ p ∈ L, dyadic i p.1) (steps : List (Finset E × ℕ)) :
    (seriesLaw L steps).length = L.length + steps.length ∧
    (∀ p ∈ seriesLaw L steps, dyadic (i + (steps.map Prod.snd).sum) p.1) := by
  induction steps generalizing L i with
  | nil => simpa [seriesLaw] using h
  | cons ak steps ih =>
    obtain ⟨a,k⟩ := ak
    obtain ⟨hlen, hstep⟩ := ih (mixLaw a ((1/2 : ℚ)^k) L) (i+k)
      (mixLaw_dyadic a i k L h)
    constructor
    · change (seriesLaw (mixLaw a ((1/2 : ℚ)^k) L) steps).length =
        L.length + ((a,k) :: steps).length
      rw [hlen]
      simp only [mixLaw, List.length_cons, List.length_map]
      omega
    · exact fun p hp => by
        simpa only [seriesLaw, List.map_cons, List.sum_cons, Nat.add_assoc] using hstep p hp

#print axioms dyadic_bracket_bounded
#print axioms seriesLaw_size_and_dyadic
end LeanSuite.SamplingThinning
