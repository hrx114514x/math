import Suite.RankV10AffineOriginJet
import Suite.RankV10ChartHilbertDefect

namespace PPTRank
open MvPolynomial
open scoped BigOperators
set_option maxHeartbeats 2100000

/-- Degree k binary forms have k+1 coefficients. -/
theorem binary_homogeneous_finrank (k : ℕ) :
    Module.finrank ℂ (homogeneousSubmodule (Fin 2) ℂ k) = k+1 := by
  classical
  let T : Set (Fin 2 →₀ ℕ) := {v | Finsupp.weight (1 : Fin 2 → ℕ) v = k}
  have hweight (v : Fin 2 →₀ ℕ) :
      Finsupp.weight (1 : Fin 2 → ℕ) v = Multiset.card v.toMultiset := by
    rw [Finsupp.card_toMultiset,Finsupp.weight_apply]
    simp only [Pi.one_apply,nsmul_eq_mul,mul_one,id,Nat.cast_id] <;> rfl
  let e : T ≃ Sym (Fin 2) k := {
    toFun := fun v => Sym.mk v.1.toMultiset ((hweight v.1).symm.trans v.2)
    invFun := fun s => ⟨s.1.toFinsupp,by
      change Finsupp.weight _ _ = _
      rw [hweight,Multiset.toFinsupp_toMultiset]
      exact s.2⟩
    left_inv := fun v => Subtype.ext (Finsupp.toMultiset_toFinsupp v.1)
    right_inv := fun s => Subtype.ext (Multiset.toFinsupp_toMultiset s.1)
  }
  letI : Fintype T := Fintype.ofEquiv (Sym (Fin 2) k) e.symm
  rw [← weightedHomogeneousSubmodule_one,
    weightedHomogeneousSubmodule_eq_finsupp_supported]
  change Module.finrank ℂ (Finsupp.supported ℂ ℂ T) = _
  rw [(Finsupp.supportedEquivFinsupp (R := ℂ) T).finrank_eq,Module.finrank_finsupp_self,
    Fintype.card_congr e,Sym.card_sym_eq_choose,Fintype.card_fin,show 2+k-1=k+1 by omega]
  exact Nat.choose_succ_self_right k

/-- Independent leading forms of exact degree k contained in the
ideal modulo order k+1 generate the whole degree-k layer. -/
theorem origin_ideal_power_le_sup_of_independent_leading_forms
    (I : Ideal (MvPolynomial (Fin 2) ℂ)) (k : ℕ)
    (p : Fin (k+1) → homogeneousSubmodule (Fin 2) ℂ k)
    (hp : LinearIndependent ℂ p)
    (hmem : ∀ i, (p i : MvPolynomial (Fin 2) ℂ) ∈ I ⊔ (affineJetPointIdeal 0)^(k+1)) :
    (affineJetPointIdeal (0 : Fin 2 → ℂ))^k ≤ I ⊔ (affineJetPointIdeal 0)^(k+1) := by
  classical
  letI : FiniteDimensional ℂ (homogeneousSubmodule (Fin 2) ℂ k) :=
    Module.finite_of_finrank_pos (by rw [binary_homogeneous_finrank]; omega)
  have hSpan := hp.span_eq_top_of_card_eq_finrank (by rw [binary_homogeneous_finrank,Fintype.card_fin])
  let K := I ⊔ (affineJetPointIdeal 0)^(k+1)
  let S := (K.restrictScalars ℂ).comap (homogeneousSubmodule (Fin 2) ℂ k).subtype
  have hAll : ⊤ ≤ S := hSpan ▸ (Submodule.span_le.mpr (by
    rintro _ ⟨i,rfl⟩
    exact hmem i))
  intro f hf
  have hf0 : f ∈ affineOrderIdeal k := (affine_order_ideal_eq_origin_point_power k).symm ▸ hf
  let g := homogeneousComponent k f
  have hg : g ∈ K :=
    hAll (show (⟨g,homogeneousComponent_isHomogeneous _ _⟩ : homogeneousSubmodule (Fin 2) ℂ k) ∈ ⊤ by simp)
  have hrem : f-g ∈ (affineJetPointIdeal (0 : Fin 2 → ℂ))^(k+1) := by
    rw [← affine_order_ideal_eq_origin_point_power]
    intro e he
    rw [coeff_sub,coeff_homogeneousComponent]
    by_cases h : e.degree = k
    · simp [h]
    · rw [if_neg h,hf0 e (by omega),sub_zero]
  have he := K.add_mem (le_sup_right (a := I) (b := (affineJetPointIdeal (0 : Fin 2 → ℂ))^(k+1)) hrem) hg
  rwa [sub_add_cancel] at he

#print axioms binary_homogeneous_finrank
#print axioms origin_ideal_power_le_sup_of_independent_leading_forms
end PPTRank
