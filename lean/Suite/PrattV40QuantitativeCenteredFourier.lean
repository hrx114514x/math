import Suite.PrattV14FourierEnergy

namespace QuantitativePratt
open scoped BigOperators ComplexConjugate
noncomputable section

def centeredAtom (p : ℕ) [NeZero p] (z x : ZMod p) : ℂ :=
  (if x = z then 1 else 0) - (p : ℂ)⁻¹

theorem centered_atom_fourier (p : ℕ) [NeZero p] (a z : ZMod p) :
    (∑ x : ZMod p, centeredAtom p z x * ZMod.stdAddChar (a*x)) =
      if a = 0 then 0 else ZMod.stdAddChar (a*z) := by
  classical
  have hp : (p : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne p
  simp only [centeredAtom, sub_mul, Finset.sum_sub_distrib]
  rw [← Finset.mul_sum, Pratt.finite_stdChar_orthogonality]
  simp_rw [ite_mul, one_mul, zero_mul]
  by_cases h : a = 0
  · simp [h,hp]
  · simp [h]

def weightedCenteredCross {Ω : Type*} (W : Finset Ω) (p q : ℕ) [NeZero p] [NeZero q]
    (w : Ω → ℂ) (A : Ω → ZMod p) (B : Ω → ZMod q)
    (x : ZMod p) (y : ZMod q) : ℂ :=
  ∑ ω ∈ W, w ω * centeredAtom p (A ω) x * centeredAtom q (B ω) y

theorem centered_cross_pair_fourier {Ω : Type*} (W : Finset Ω)
    (p q : ℕ) [NeZero p] [NeZero q] (w : Ω → ℂ) (A : Ω → ZMod p) (B : Ω → ZMod q)
    (a : ZMod p) (b : ZMod q) :
    (∑ x : ZMod p, ∑ y : ZMod q,
      weightedCenteredCross W p q w A B x y *
        (ZMod.stdAddChar (a*x) * ZMod.stdAddChar (b*y))) =
      if a = 0 ∨ b = 0 then 0 else
        ∑ ω ∈ W, w ω * ZMod.stdAddChar (a*A ω) * ZMod.stdAddChar (b*B ω) := by
  classical
  simp only [weightedCenteredCross, Finset.sum_mul]
  have hcalc (ω : Ω) :
      (∑ x : ZMod p, ∑ y : ZMod q,
        w ω * centeredAtom p (A ω) x * centeredAtom q (B ω) y *
          (ZMod.stdAddChar (a*x) * ZMod.stdAddChar (b*y))) =
        w ω * (∑ x : ZMod p, centeredAtom p (A ω) x * ZMod.stdAddChar (a*x)) *
          (∑ y : ZMod q, centeredAtom q (B ω) y * ZMod.stdAddChar (b*y)) := by
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm (s := (Finset.univ : Finset (ZMod q))) (t := (Finset.univ : Finset (ZMod p)))]
    exact Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun y _ => by ring))
  have hreorder :
    (∑ x : ZMod p, ∑ y : ZMod q, ∑ ω ∈ W,
      w ω * centeredAtom p (A ω) x * centeredAtom q (B ω) y *
        (ZMod.stdAddChar (a*x) * ZMod.stdAddChar (b*y))) =
      ∑ ω ∈ W, ∑ x : ZMod p, ∑ y : ZMod q,
        w ω * centeredAtom p (A ω) x * centeredAtom q (B ω) y *
          (ZMod.stdAddChar (a*x) * ZMod.stdAddChar (b*y)) := by
    simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (ZMod q))) (t := W)]
    rw [Finset.sum_comm]
  rw [hreorder]
  simp_rw [hcalc, centered_atom_fourier]
  by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> simp [ha,hb]

#print axioms centered_atom_fourier
#print axioms centered_cross_pair_fourier
end
end QuantitativePratt
