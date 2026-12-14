import Suite.PrattV14FourierIntervalError
import Suite.PrattV14SieveMajorant

namespace Pratt
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 650000

theorem stdChar_interval_indicator_fourier (s : ℕ) [NeZero s]
    (M : Finset ℕ) (a : ZMod s) :
    (∑ m∈M, if (m:ZMod s)=a then (1:ℂ) else 0) =
      (s:ℂ)⁻¹ * ∑ t : ZMod s,
        (∑ m∈M, (ZMod.stdAddChar (t*(m:ZMod s)):ℂ)) *
          (ZMod.stdAddChar (-(t*a)):ℂ) := by
  classical
  have hs : (s:ℂ)≠0 := by exact_mod_cast NeZero.ne s
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m _
  have Hprod (t : ZMod s) : (ZMod.stdAddChar (t*(m:ZMod s)):ℂ) *
      (ZMod.stdAddChar (-(t*a)):ℂ) = (ZMod.stdAddChar (((m:ZMod s)-a)*t):ℂ) := by
    have he : t*(m:ZMod s)+ -(t*a)=((m:ZMod s)-a)*t := by ring
    rw [← he,AddChar.map_add_eq_mul]
  simp_rw [Hprod,finite_stdChar_orthogonality,sub_eq_zero]
  split <;> simp [hs]

/-- Fourier expansion of the exact upper-sieve sum before reducing
    denominators, valid at every natural-number q, including nonunits. -/
theorem upperSieve_fourier_raw {I : Type*} [Fintype I] [DecidableEq I]
    (B : I→Finset ℕ) (K : I→ℕ) (M : Finset ℕ) (q : ℕ)
    (hP : ∀ i p,p∈B i→p.Prime) :
    (∑ u : UpperSieveChoices B K,
      (upperSieveSign u:ℂ) * (∑ m∈M,
        if (m:ZMod (upperSieveDenominator u)) =
          squarefreeNegInvPerm _ (upperSieveDenominator_squarefree hP u)
            (q:ZMod (upperSieveDenominator u)) then (1:ℂ) else 0)) =
    ∑ u : UpperSieveChoices B K,
      letI : NeZero (upperSieveDenominator u) := ⟨(upperSieveDenominator_squarefree hP u).ne_zero⟩
      (upperSieveSign u:ℂ) * ((upperSieveDenominator u:ℂ)⁻¹ *
        (∑ t : ZMod (upperSieveDenominator u),
          (∑ m∈M, (ZMod.stdAddChar (t*(m:ZMod (upperSieveDenominator u))):ℂ)) *
            (ZMod.stdAddChar (-(t * squarefreeNegInvPerm _
              (upperSieveDenominator_squarefree hP u)
              (q:ZMod (upperSieveDenominator u)))):ℂ))) := by
  apply Finset.sum_congr rfl
  intro u _
  letI : NeZero (upperSieveDenominator u) :=
    ⟨(upperSieveDenominator_squarefree hP u).ne_zero⟩
  rw [stdChar_interval_indicator_fourier]

#print axioms stdChar_interval_indicator_fourier
#print axioms upperSieve_fourier_raw
end
end Pratt
