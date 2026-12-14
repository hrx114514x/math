import Suite.PrattResumeLabelBoundaryLargeMultipliers
import Suite.PrattResumeLabelBoundarySmallCentered

namespace Pratt
open Filter
open scoped BigOperators Classical Topology
noncomputable section
set_option maxHeartbeats 2600000

def prattLabelActualBoundaryPairs (X : ℕ) : Finset (ℕ×ℕ) :=
  (((Finset.Icc (X+1) (2*X)).filter Nat.Prime)×ˢ((Finset.Icc 1 (2*X)).filter Nat.Prime)).filter
    (fun z=> z.2∣z.1-1 ∧ z.2∉prattLabelSourceCutoff X)

def prattLabelActualBoundaryDiagonal (X : ℕ) (g : ℕ→ℝ) (c : ℝ) : ℝ :=
  ∑ z∈prattLabelActualBoundaryPairs X,prattLabelCentered g c z.2^2

/-- Genuine entire boundary-diagonal bound in §4, with arbitrarily
small coefficient of the true normalized moment envelope and an
arbitrary-o(1) normalized error. Interior and off-diagonal remain separate. -/
theorem pratt_label_actual_boundary_diagonal (d ν δ : ℝ) (hd : 0<d) (hν : 0<ν) (hδ : 0<δ) :
    ∃ T : ℝ,1≤T ∧ ∀ X : ℕ,0<X →
      let U := Real.log (X:ℝ)
      T≤U → ∀ (g : ℕ→ℝ) (c u : ℝ), (∀ q,q.Prime→|g q|≤1) → |c|≤8 → U≤u →
        prattLabelActualBoundaryDiagonal X g c ≤
          ν*(X:ℝ)*(prattLabelMomentEnvelope (prattLabelCenteredActualMoment g c) d u*(1+U)^d)+
            δ*(X:ℝ)*U^d := by
  obtain ⟨B,T₁,C,hB,hT₁,hC,H₁⟩ := pratt_label_centered_boundary_large_multipliers ν hν
  obtain ⟨T₂,hT₂,H₂⟩ := pratt_label_centered_boundary_small_multipliers B d (δ/2)
    (by linarith) hd (by positivity)
  have hCdec : Tendsto (fun U : ℝ=>C*U^(-7:ℝ)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<7)).const_mul C
  obtain ⟨T₃,hT₃⟩:=eventually_atTop.mp (hCdec.eventually (eventually_lt_nhds (show 0<δ/2 by positivity)))
  let T := max T₁ (max T₂ (max T₃ (Real.exp 1)))
  refine ⟨T,(by linarith : 1≤T₁).trans (le_max_left _ _),?_⟩
  intro X hX
  dsimp only
  intro hU g c u hg hc hu
  let U := Real.log (X:ℝ)
  let V := prattLabelActualBoundaryPairs X
  let Small (z : ℕ×ℕ) : Prop := (((z.1-1)/z.2:ℕ):ℝ)≤U^B
  let Y := prattLabelCentered g c
  have hU₁ : T₁≤U := (le_max_left _ _).trans hU
  have hU₂ : T₂≤U := (le_max_left _ _).trans ((le_max_right _ _).trans hU)
  have hU₃ : T₃≤U := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hU))
  have heU : Real.exp 1≤U := (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hU))
  have hLogU : 1≤Real.log U := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) heU
  have hU₀ : 0<U := by linarith
  have hPow : 1≤U^d := by
    simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_le (by linarith : 1≤U) hd.le
  have hV (z : ℕ×ℕ) (hz : z∈V) : z.1.Prime ∧ X<z.1 ∧ z.1≤2*X ∧ z.2.Prime ∧
      z.2≤2*X ∧ z.2∣z.1-1 ∧ z.2∉prattLabelSourceCutoff X := by
    obtain ⟨hP,hD⟩:=Finset.mem_filter.mp hz
    obtain ⟨hA,hB⟩:=Finset.mem_product.mp hP
    obtain ⟨ha,hap⟩:=Finset.mem_filter.mp hA
    obtain ⟨hb,hbp⟩:=Finset.mem_filter.mp hB
    obtain ⟨hLa,hRa⟩:=Finset.mem_Icc.mp ha
    obtain ⟨_,hRb⟩:=Finset.mem_Icc.mp hb
    exact ⟨hap,by omega,hRa,hbp,hRb,hD.1,hD.2⟩
  have hSmall :
      (∑ z∈V.filter Small,Y z.2^2)≤(δ/2)*(X:ℝ)*U^d := by
    apply H₂ X hX hU₂ _ g c hg hc
    intro z hz
    obtain ⟨hzV,hzS⟩:=Finset.mem_filter.mp hz
    obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩:=hV z hzV
    exact ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,hzS⟩
  have hLarge := H₁ X hX hU₁ hLogU (V.filter (fun z=>¬Small z)) g c d u hg hc hd.le hu (by
    intro z hz
    obtain ⟨hzV,hzS⟩:=Finset.mem_filter.mp hz
    obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩:=hV z hzV
    have HH : ⌊(X:ℝ)*Real.exp (-Real.sqrt U)⌋₊<z.2 := by
      apply lt_of_not_ge
      intro h
      exact h₇ (Finset.mem_Icc.mpr ⟨h₄.pos,h⟩)
    exact ⟨h₁,h₂,h₃,h₄,h₆,HH,lt_of_not_ge hzS⟩)
  have hSmallTail : C*(X:ℝ)*U^(-7:ℝ)≤(δ/2)*(X:ℝ)*U^d := by
    have H := mul_le_mul_of_nonneg_right (hT₃ U hU₃).le (Nat.cast_nonneg X)
    calc
      _ = (C*U^(-7:ℝ))*(X:ℝ) := by ring
      _ ≤ (δ/2)*(X:ℝ) := H
      _ ≤ _ := le_mul_of_one_le_right (by positivity) hPow
  change (∑ z∈V,Y z.2^2)≤_
  rw [←Finset.sum_filter_add_sum_filter_not V Small]
  have H := add_le_add hSmall (hLarge.trans (add_le_add_left hSmallTail _))
  exact H.trans_eq (by ring)

#print axioms pratt_label_actual_boundary_diagonal
end
end Pratt
