import Suite.FKSSamplingCapacityUnifiedWidth

namespace FKS
set_option maxHeartbeats 4000000

theorem sampling_tracked_ordinary_width_mono (n : ℕ) {m v d s M V D S : ℕ}
    (hm : m≤M) (hv : v≤V) (hd : d≤D) (hs : s≤S) :
    samplingTrackedOrdinaryWidth n m v d s≤samplingTrackedOrdinaryWidth n M V D S := by
  have hdet {i j k l : ℕ} (hi : i≤k) (hj : j≤l) :
      samplingDetGridExponent i j≤samplingDetGridExponent k l := by
    unfold samplingDetGridExponent
    rw [pow_two,pow_two]
    exact Nat.add_le_add (Nat.mul_le_mul hi hi) (Nat.mul_le_mul (by omega) hi)
  have h₀ := hdet hm hv
  have h₁ := hdet hm (show m+v≤M+V from Nat.add_le_add hm hv)
  have h₂ := sampling_gaussian_width_monotone
    (show m+v+1≤M+V+1 by omega) (show m+2≤M+2 by omega) (show m+2≤M+2 by omega)
  have h₃ : samplingReducedOperationExponent n (samplingDetGridExponent m v)≤
      samplingReducedOperationExponent n (samplingDetGridExponent M V) := by
    unfold samplingReducedOperationExponent
    omega
  have h₄ : samplingCompressionPivotBits m≤samplingCompressionPivotBits M := by
    unfold samplingCompressionPivotBits
    exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) (by omega)) (by omega)
  have h₅ : (m+1)*(1+samplingExplicitFuel n+n+n*n)+m≤
      (M+1)*(1+samplingExplicitFuel n+n+n*n)+M :=
    Nat.add_le_add (Nat.mul_le_mul_right _ (by omega)) hm
  dsimp only [samplingTrackedOrdinaryWidth]
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega))
      (Nat.add_le_add_right (Nat.add_le_add
        (Nat.add_le_add (Nat.add_le_add hd (Nat.mul_le_mul hm h₀))
          (Nat.mul_le_mul hm (Nat.add_le_add hm h₁))) h₂) _))
    (Nat.add_le_add_left h₀ _)) (by omega))
    (Nat.add_le_add_left (Nat.mul_le_mul_left _
      (Nat.add_le_add (Nat.add_le_add hs (Nat.mul_le_mul h₄ h₅)) h₄)) _)

/-- Fixed polynomial in the original capacity parameters, including the
original-edge Gaussian compressor in addition to the clone engine. -/
def capGridFullTrackedWidth (E V : Type) [Fintype E] [Fintype V]
    (n bits : ℕ) : ℕ :=
  let m := Fintype.card E
  capGridNonadaptiveTrackedWidth E V n bits n n +
    samplingGaussianPolynomialWidth (m+1) (m+2) (m+2)

theorem cap_grid_full_width_receivers {E V : Type} [LinearOrder E] [Fintype E]
    [LinearOrder V] [Fintype V] (ed : E→Finset V) (q : E→ℚ) :
    let m := Fintype.card E
    let b := (capGridBigLabels ed (capGridInputMass q)).length
    let n := capGridSize V b
    let D := capGridInputDen q
    let bits := samplingInputDenBits q
    let U := capGridFinalListEnvelope E V b
    let d := capGridRationalDrawBudget n bits
    let W := capGridFullTrackedWidth E V n bits
    1+Nat.clog 2 b+Nat.clog 2 D≤W ∧
    Nat.clog 2 m+Nat.clog 2 D+
      (capGridBaseListEnvelope n)*capGridCloneBitBudget n (D.log2+1)≤W ∧
    1+2*(d+samplingCompressionPivotBits m*U+samplingCompressionPivotBits m)≤W ∧
    samplingGaussianPolynomialWidth (m+1) (m+2) (m+2)≤W ∧
    ∀ me ve de se : ℕ, me≤n → ve≤n → de≤n*(bits+1) →
      se≤capGridCloneBitBudget n (bits+1) → samplingTrackedOrdinaryWidth n me ve de se≤W := by
  intro m b n D bits U d W
  obtain ⟨hFront,hCircle,hCompressed,_⟩ := cap_grid_common_capacity_width_dominates ed q
  obtain ⟨hCap,hClone⟩ := cap_grid_nonadaptive_width_join E V n bits n n
  have hJ : capGridNonadaptiveTrackedWidth E V n bits n n≤W := Nat.le_add_right _ _
  exact ⟨hFront.trans (hCap.trans hJ),hCircle.trans (hCap.trans hJ),
    hCompressed.trans (hCap.trans hJ),Nat.le_add_left _ _,
    fun me ve de se hm hv hd hs =>
      (sampling_tracked_ordinary_width_mono n hm hv hd hs).trans (hClone.trans hJ)⟩

#print axioms cap_grid_full_width_receivers
end FKS
