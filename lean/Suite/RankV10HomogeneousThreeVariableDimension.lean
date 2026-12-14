import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Sym.Card
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Data.Complex.Basic

namespace PPTRank
set_option maxHeartbeats 1900000

/-- Actual dimension of the dth homogeneous piece of the three-variable
polynomial ring, not an assumed Hilbert-series input. Exponents become
multisets of cardinality d, then stars and bars computes the rank. -/
theorem homogeneous_three_variable_finrank (d : ℕ) :
    Module.finrank ℂ (MvPolynomial.homogeneousSubmodule (Fin 3) ℂ d) = (d+2).choose 2 := by
  classical
  let T : Set (Fin 3 →₀ ℕ) := {v | Finsupp.weight (1 : Fin 3 → ℕ) v = d}
  have hweight (v : Fin 3 →₀ ℕ) :
      Finsupp.weight (1 : Fin 3 → ℕ) v = Multiset.card v.toMultiset := by
    rw [Finsupp.card_toMultiset,Finsupp.weight_apply]
    simp only [Pi.one_apply,nsmul_eq_mul,mul_one,id,Nat.cast_id] <;> rfl
  let e : T ≃ Sym (Fin 3) d := {
    toFun := fun v => Sym.mk v.1.toMultiset ((hweight v.1).symm.trans v.2)
    invFun := fun s => ⟨s.1.toFinsupp,by
      change Finsupp.weight _ _ = _
      rw [hweight,Multiset.toFinsupp_toMultiset]
      exact s.2⟩
    left_inv := fun v => Subtype.ext (Finsupp.toMultiset_toFinsupp v.1)
    right_inv := fun s => Subtype.ext (Multiset.toFinsupp_toMultiset s.1)
  }
  letI : Fintype T := Fintype.ofEquiv (Sym (Fin 3) d) e.symm
  rw [← MvPolynomial.weightedHomogeneousSubmodule_one,
    MvPolynomial.weightedHomogeneousSubmodule_eq_finsupp_supported]
  change Module.finrank ℂ (Finsupp.supported ℂ ℂ T) = _
  rw [(Finsupp.supportedEquivFinsupp (R := ℂ) T).finrank_eq,Module.finrank_finsupp_self,
    Fintype.card_congr e,Sym.card_sym_eq_choose,Fintype.card_fin,
    show 3+d-1=d+2 by omega]
  exact Nat.choose_symm_of_eq_add (show d+2=d+2 from rfl)

#print axioms homogeneous_three_variable_finrank
end PPTRank
