import Suite.RankV10CoprimeHilbertDefect

namespace PPTRank
open scoped Matrix BigOperators
set_option maxHeartbeats 2500000

/-- Actual dimension of the dth homogeneous piece of the three-variable
polynomial ring, not an assumed Hilbert-series input. Exponents become
multisets of cardinality d, then stars and bars computes the rank. -/
theorem homogeneous_card_three_finrank {σ : Type*} [Fintype σ] (hσ : Fintype.card σ = 3) (d : ℕ) :
    Module.finrank ℂ (MvPolynomial.homogeneousSubmodule σ ℂ d) = (d+2).choose 2 := by
  classical
  let T : Set (σ →₀ ℕ) := {v | Finsupp.weight (1 : σ → ℕ) v = d}
  have hweight (v : σ →₀ ℕ) :
      Finsupp.weight (1 : σ → ℕ) v = Multiset.card v.toMultiset := by
    rw [Finsupp.card_toMultiset,Finsupp.weight_apply]
    simp only [Pi.one_apply,nsmul_eq_mul,mul_one,id,Nat.cast_id] <;> rfl
  let e : T ≃ Sym σ d := {
    toFun := fun v => Sym.mk v.1.toMultiset ((hweight v.1).symm.trans v.2)
    invFun := fun s => ⟨s.1.toFinsupp,by
      change Finsupp.weight _ _ = _
      rw [hweight,Multiset.toFinsupp_toMultiset]
      exact s.2⟩
    left_inv := fun v => Subtype.ext (Finsupp.toMultiset_toFinsupp v.1)
    right_inv := fun s => Subtype.ext (Multiset.toFinsupp_toMultiset s.1)
  }
  letI : Fintype T := Fintype.ofEquiv (Sym σ d) e.symm
  rw [← MvPolynomial.weightedHomogeneousSubmodule_one,
    MvPolynomial.weightedHomogeneousSubmodule_eq_finsupp_supported]
  change Module.finrank ℂ (Finsupp.supported ℂ ℂ T) = _
  rw [(Finsupp.supportedEquivFinsupp (R := ℂ) T).finrank_eq,Module.finrank_finsupp_self,
    Fintype.card_congr e,Sym.card_sym_eq_choose,hσ,
    show 3+d-1=d+2 by omega]
  exact Nat.choose_symm_of_eq_add (show d+2=d+2 from rfl)

theorem three_card_maximal_minor_graded_hilbert_defect_coprime
    {σ : Type*} [Fintype σ] (hσ : Fintype.card σ = 3) {n : ℕ} (d : ℕ)
    (A : Matrix (Fin (n+1)) (Fin n) (MvPolynomial σ ℂ))
    (hA : ∀ i k, (A i k).IsHomogeneous 1)
    (j : Fin (n+1)) (hj : (A.submatrix j.succAbove id).det ≠ 0)
    (hcop : ∀ g, Irreducible g → ¬ ∀ j : Fin (n+1), g ∣ (A.submatrix j.succAbove id).det) :
    Module.finrank ℂ ((MvPolynomial.homogeneousSubmodule σ ℂ (d+n+1)) ⧸
      LinearMap.range (gradedMaximalMinorMap A hA d)) = (n+1).choose 2 := by
  have hF (k : ℕ) : FiniteDimensional ℂ (MvPolynomial.homogeneousSubmodule σ ℂ k) :=
    FiniteDimensional.of_finrank_pos (by rw [homogeneous_card_three_finrank hσ]; exact Nat.choose_pos (by omega))
  letI : FiniteDimensional ℂ (MvPolynomial.homogeneousSubmodule σ ℂ d) := hF d
  letI : FiniteDimensional ℂ (MvPolynomial.homogeneousSubmodule σ ℂ (d+1)) := hF (d+1)
  letI : FiniteDimensional ℂ (MvPolynomial.homogeneousSubmodule σ ℂ (d+n+1)) := hF (d+n+1)
  obtain ⟨hinj,hexact⟩ := graded_maximal_minor_exact_sequence_coprime d A hA j hj hcop
  have h1 := (LinearEquiv.ofInjective (gradedLinearMatrixMul A hA d) hinj).finrank_eq
  rw [hexact] at h1
  have h2 := (gradedMaximalMinorMap A hA d).finrank_range_add_finrank_ker
  have h3 := Submodule.finrank_quotient_add_finrank (LinearMap.range (gradedMaximalMinorMap A hA d))
  have hcol (k t : ℕ) [FiniteDimensional ℂ (MvPolynomial.homogeneousSubmodule σ ℂ k)] :
      Module.finrank ℂ (HomogeneousColumn σ k (Fin t)) = t * (k+2).choose 2 := by
    letI : Module.Free ℂ (MvPolynomial.homogeneousSubmodule σ ℂ k) := Module.Free.of_divisionRing ℂ _
    let e := Pi.basis (fun _ : Fin t => Module.finBasis ℂ (MvPolynomial.homogeneousSubmodule σ ℂ k))
    rw [Module.finrank_eq_card_basis e,Fintype.card_sigma]
    simp only [homogeneous_card_three_finrank hσ,Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,nsmul_eq_mul,Nat.cast_id]
  rw [hcol] at h1
  rw [hcol] at h2
  rw [homogeneous_card_three_finrank hσ] at h3
  have h4 := determinantal_hilbert_defect_arithmetic n (d+1)
  have hnm : d+1+n+2 = d+n+1+2 := by omega
  rw [hnm,show d+1+1 = d+2 by omega] at h4
  omega

#print axioms homogeneous_card_three_finrank
#print axioms three_card_maximal_minor_graded_hilbert_defect_coprime
end PPTRank
