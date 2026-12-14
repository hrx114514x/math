import Suite.FKSSamplingOracleScoringCharge
import Suite.FKSSamplingDeterministicUpdate

namespace FKS
open scoped BigOperators
open LeanSuite.SamplingThinning
set_option linter.unusedSectionVars false
set_option maxHeartbeats 4300000
variable {E : Type} [LinearOrder E] [Fintype E]

theorem sampling_max_zero_grid (D : ℕ) (a : ℚ) (h : denominatorGrid D a) :
    denominatorGrid D (max a 0) := by
  by_cases H : a≤0
  · simpa only [max_eq_right H] using denominatorGrid_zero D
  · simpa only [max_eq_left (le_of_not_ge H)] using h

theorem sampling_deficit_rat_grid (D : ℕ) (y : E→ℚ) (L : List (SamplingAtom E)) (γ : ℚ)
    (hY : ∀ e,denominatorGrid D (y e)) (hL : ∀ a∈L,denominatorGrid D a.1)
    (hγ : denominatorGrid D γ) (e : E) :
    denominatorGrid D (samplingDeficitRat y L γ e) := by
  unfold samplingDeficitRat
  exact sampling_max_zero_grid D _
    (denominatorGrid_sub (denominatorGrid_add (hY e) hγ)
      (denominatorGrid_marginal D e L hL))

/-- Every actual normalized oracle price has the same integer grid:
clearing the common input denominator cancels it in the quotient.
The sole new grid integer is the numerator of the maximum deficit. -/
theorem sampling_actual_normalized_price_grid (D : ℕ) (hD : 0<D)
    (y : E→ℚ) (L : List (SamplingAtom E)) (γ : ℚ) (e₀ : E)
    (hY : ∀ e,denominatorGrid D (y e)) (hL : ∀ a∈L,denominatorGrid D a.1)
    (hγ : denominatorGrid D γ)
    (hPos : 0<samplingDeficitMaximum y L γ e₀)
    (hMax : samplingDeficitMaximum y L γ e₀≤2) :
    let h (e : E) := samplingDeficitRat y L γ e/samplingDeficitMaximum y L γ e₀
    ∃ P : ℕ,0<P ∧ P≤2*D ∧ ∀ e,0≤h e∧h e≤1∧denominatorGrid P (h e) := by
  intro h
  let δ := samplingDeficitMaximum y L γ e₀
  have HM : δ∈(Finset.univ.image (samplingDeficitRat y L γ)) := Finset.max'_mem _ _
  obtain ⟨g,_,hg⟩ := Finset.mem_image.mp HM
  obtain ⟨Z,hZ⟩ := sampling_deficit_rat_grid D y L γ hY hL hγ g
  rw [hg] at hZ
  have hDq : (0:ℚ)<D := by exact_mod_cast hD
  have hδ : 0<δ := hPos
  have hZq : (0:ℚ)<Z := by rw [← hZ]; exact mul_pos hδ hDq
  have hZi : 0<Z := by exact_mod_cast hZq
  let P := Z.toNat
  have hPE : (P:ℤ)=Z := Int.toNat_of_nonneg hZi.le
  have hPEq : (P:ℚ)=(Z:ℚ) := by exact_mod_cast hPE
  have hP : 0<P := by omega
  have hB : P≤2*D := by
    have H : (P:ℚ)≤2*(D:ℚ) := by
      rw [hPEq,← hZ]
      exact mul_le_mul_of_nonneg_right hMax hDq.le
    exact_mod_cast H
  refine ⟨P,hP,hB,?_⟩
  intro e
  have hE : samplingDeficitRat y L γ e≤δ :=
    Finset.le_max' _ _ (Finset.mem_image.mpr ⟨e,Finset.mem_univ _,rfl⟩)
  refine ⟨div_nonneg (le_max_right _ _) hδ.le,(div_le_one hδ).mpr hE,?_⟩
  obtain ⟨Q,hQ⟩ := sampling_deficit_rat_grid D y L γ hY hL hγ e
  refine ⟨Q,?_⟩
  change samplingDeficitRat y L γ e/δ*(P:ℚ)=(Q:ℚ)
  rw [hPEq,← hZ,← mul_assoc,(div_mul_cancel₀ _ hδ.ne'),hQ]

/-- The executable outer threshold values use only the common price
integer grid and one added unit; all comparisons can share this grid. -/
theorem sampling_rat_thresholds_on_grid (h : E→ℚ) (D : ℕ)
    (hGrid : ∀ e,denominatorGrid D (h e)) (hh : ∀ e,0≤h e∧h e≤1)
    (τ : ℚ) (hτ : τ∈samplingRatThresholds h) :
    denominatorGrid D τ ∧ 0≤τ ∧ τ≤(Fintype.card E+1:ℕ) := by
  unfold samplingRatThresholds at hτ
  rcases Finset.mem_insert.mp hτ with hSum|hImage
  · subst τ
    obtain ⟨hGrid',h0,h1⟩ := sampling_price_on_grid h D hGrid hh (Finset.univ : Finset E)
    have hOne : denominatorGrid D 1 := ⟨D,by simp⟩
    refine ⟨denominatorGrid_add hGrid' hOne,by
      change 0≤samplingRatPrice h Finset.univ+1
      linarith only [h0],?_⟩
    change samplingRatPrice h Finset.univ+1≤_
    exact_mod_cast (add_le_add_right h1 (1:ℚ))
  · obtain ⟨e,_,rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hImage).1
    refine ⟨hGrid e,(hh e).1,(hh e).2.trans ?_⟩
    exact_mod_cast (show 1≤Fintype.card E+1 by omega)

#print axioms sampling_actual_normalized_price_grid
#print axioms sampling_rat_thresholds_on_grid
end FKS
