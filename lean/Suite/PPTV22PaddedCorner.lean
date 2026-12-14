import Suite.PPTV22Padding

namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators ComplexOrder
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I]
variable (H : I→Type) [∀ i,Fintype (H i)] [∀ i,DecidableEq (H i)]
local notation "K" => (Σ i,H i)

theorem any_choi_separable_compression (X : Matrix (K×K) (K×K) ℂ)
    (h : productSeparable X) (i j : I) :
    productSeparable (X.submatrix (pairBlockEmbed H i j) (pairBlockEmbed H i j)) := by
  have hh := productSeparable_localCongruences (oneBlockInclusion H i)ᴴ
    (oneBlockInclusion H j)ᴴ X h
  rw [kronecker_projection,Matrix.conjTranspose_conjTranspose,coordinateSlice_compress] at hh
  exact hh

theorem identity_corner (i j : I) :
    (1:Matrix (K×K) (K×K) ℂ).submatrix (pairBlockEmbed H i j) (pairBlockEmbed H i j)=1 := by
  ext p q
  simp [Matrix.one_apply,(pairBlockEmbed_injective H i j).eq_iff]

variable {A : Type} [Fintype A] [DecidableEq A]
local notation "M" => Matrix A A ℂ
local notation "J" => PPTChoi.choi

theorem padded_power_noise_corner (G : M→ₗ[ℂ]M) (r n : ℕ) (hr : 0<r) (t : ℂ)
    (hT : ∀ X, (G X).trace=X.trace) (hU : G 1=1) :
    let P := assembledBlockLinearMap (padTypes A r) (padMaps G r)
    let Theta := t•P+(1-t)•depolarizeMap
    let e := pairBlockEmbed (padTypes A r) false false
    (J (iterPositive Theta n)).submatrix e e =
      t^(n+1)•J (iterPositive G n)+
      ((1-t^(n+1)) * ((Fintype.card A+r:ℕ):ℂ)⁻¹) • (1:Matrix (A×A) (A×A) ℂ) := by
  let P := assembledBlockLinearMap (padTypes A r) (padMaps G r)
  obtain ⟨u,tr⟩ := padMaps_unital_tp G r hr hU hT
  dsimp only
  rw [depolarize_mix_powers P t tr u,choi_add_linear,choi_smul_linear,choi_smul_linear,
    depolarizeMap_choi,smul_smul,padded_card]
  have corn : (J (iterPositive P n)).submatrix (pairBlockEmbed (padTypes A r) false false)
      (pairBlockEmbed (padTypes A r) false false)=J (iterPositive G n) := by
    rw [show P=assembledBlockLinearMap (padTypes A r) (padMaps G r) by rfl,assembled_positive_power]
    have loc := padMaps_power G r n
    ext p q
    change J (assembledBlockLinearMap (padTypes A r) (dependentBlockPow (padTypes A r) (padMaps G r) n))
      (pairBlockEmbed (padTypes A r) false false p) (pairBlockEmbed (padTypes A r) false false q)=_
    rw [assembled_choi_inside,loc.1]
  have e := identity_corner (padTypes A r) false false
  let e' := pairBlockEmbed (padTypes A r) false false
  let W : Matrix ((Σ i,padTypes A r i)×(Σ i,padTypes A r i))
      ((Σ i,padTypes A r i)×(Σ i,padTypes A r i)) ℂ := 1
  let c := (1-t^(n+1))*((Fintype.card A+r:ℕ):ℂ)⁻¹
  change t^(n+1)•((J (iterPositive P n)).submatrix e' e')+
    c•(W.submatrix e' e')=_
  rw [corn,e]

#print axioms padded_power_noise_corner
end
end LeanSuite.PPTSlot
