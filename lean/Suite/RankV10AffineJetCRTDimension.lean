import Suite.RankV10AffineJetTranslation
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Defs

namespace PPTRank
open scoped BigOperators
open MvPolynomial
set_option maxHeartbeats 2100000

/-- The Chinese-remainder identification preserves complex scalar
multiplication, so the length is exactly the sum of the jet lengths. -/
theorem affine_jet_crt_finrank {J : Type*} [Fintype J]
    (x : J → Fin 2 → ℂ) (hx : Function.Injective x) (k : J → ℕ)
    (hk : ∀ j, 0 < k j) :
    Module.finrank ℂ (MvPolynomial (Fin 2) ℂ ⧸ ⨅ j, (affineJetPointIdeal (x j))^(k j)) =
      ∑ j, (k j+1).choose 2 := by
  classical
  let I j := (affineJetPointIdeal (x j))^(k j)
  have hi : Pairwise (fun i j => IsCoprime (I i) (I j)) := fun i j hij =>
    (two_distinct_affine_point_ideals_coprime (x i) (x j) (fun h => hij (hx h))).pow
  let F := Ideal.quotientInfToPiQuotient I
  let M : (MvPolynomial (Fin 2) ℂ ⧸ ⨅ j, I j) →ₗ[ℂ] (∀ j, MvPolynomial (Fin 2) ℂ ⧸ I j) :=
    { toFun := F
      map_add' := map_add F
      map_smul' := by
        intro a v
        obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective v
        ext j
        have hs (J : Ideal (MvPolynomial (Fin 2) ℂ)) :
            a • (Ideal.Quotient.mk J p) = Ideal.Quotient.mk J (C a * p) := by
          rw [Algebra.smul_def]
          change (Ideal.Quotient.mk J (C a)) * (Ideal.Quotient.mk J p) = _
          rw [map_mul]
        simpa only [F,Pi.smul_apply,RingHom.id_apply,hs,Ideal.quotientInfToPiQuotient_mk'] }
  let L := LinearEquiv.ofBijective M
    ⟨Ideal.quotientInfToPiQuotient_inj I,Ideal.quotientInfToPiQuotient_surj hi⟩
  letI (j : J) : FiniteDimensional ℂ (MvPolynomial (Fin 2) ℂ ⧸ I j) :=
    Module.finite_of_finrank_pos (by
      change 0 < Module.finrank ℂ (MvPolynomial (Fin 2) ℂ ⧸ (affineJetPointIdeal (x j))^(k j))
      rw [affine_two_variable_jet_finrank]
      exact Nat.choose_pos (by have := hk j; omega))
  rw [L.finrank_eq,Module.finrank_pi_fintype]
  simp only [I,affine_two_variable_jet_finrank]

#print axioms affine_jet_crt_finrank
end PPTRank
