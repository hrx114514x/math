import Suite.PrattResumeLabelBoundaryMultiplierShells

namespace Pratt
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 2700000

/-- Actual large-multiplier part of the manuscript's boundary diagonal,
with the genuine cutoff and the tiny normalized-envelope coefficient.
It does not by itself prove the other pieces of the second moment. -/
theorem pratt_label_centered_boundary_large_multipliers (ν : ℝ) (hν : 0<ν) :
    ∃ B T C : ℝ,10<B ∧ 2≤T ∧ 0<C ∧
      ∀ (X : ℕ),0<X →
      let U := Real.log (X:ℝ)
      T≤U → 1≤Real.log U →
      ∀ (V : Finset (ℕ×ℕ)) (g : ℕ→ℝ) (c d u : ℝ),
        (∀ q,q.Prime→|g q|≤1) → |c|≤8 → 0≤d → U≤u →
        (∀ z∈V,z.1.Prime ∧ X<z.1 ∧ z.1≤2*X ∧ z.2.Prime ∧ z.2∣z.1-1 ∧
          ⌊(X:ℝ)*Real.exp (-Real.sqrt U)⌋₊<z.2 ∧ U^B<((z.1-1)/z.2:ℕ)) →
        (∑ z∈V,prattLabelCentered g c z.2^2)≤
          ν*(X:ℝ)*(prattLabelMomentEnvelope (prattLabelCenteredActualMoment g c) d u*(1+U)^d)+
            C*(X:ℝ)*U^(-7:ℝ) := by
  obtain ⟨B,T,C,hB,hT,hC,HK⟩:=pratt_label_centered_boundary_aggregate_shells ν hν
  refine ⟨B+2,max T 2,C,by linarith,le_max_right _ _,hC,?_⟩
  intro X hX
  dsimp only
  intro hU hLogU V g c d u hg hc hd hu hV
  let U := Real.log (X:ℝ)
  let N := prattLabelBoundaryShellStart B U
  let M := prattLabelBoundaryShellEnd U
  have hU₂ : 2≤U := (le_max_right _ _).trans hU
  have hU₀ : 0<U := by linarith
  obtain ⟨hStart,hCard,hUpper⟩:=pratt_label_boundary_shell_parameters B U hU₂
  refine HK X N M hX ((le_max_left _ _).trans hU) hLogU hStart hCard hUpper V g c d u
    hg hc hd hu (fun z hz=>by
      have H := hV z hz
      exact ⟨H.1,H.2.1,H.2.2.1,H.2.2.2.1,H.2.2.2.2.1⟩) ?_
  intro z hz
  obtain ⟨hp,hp₁,hp₂,hq,hDiv,hCut,hLarge⟩:=hV z hz
  let m := (z.1-1)/z.2
  have hEq : m*z.2=z.1-1 := Nat.div_mul_cancel hDiv
  have hm₁ : 1<m := by
    have HH : 1≤U^(B+2) := by simpa only [Real.rpow_zero] using
      Real.rpow_le_rpow_of_exponent_le (by linarith : 1≤U) (by linarith : 0≤B+2)
    exact_mod_cast HH.trans_lt hLarge
  have hLX : (X:ℝ)*Real.exp (-Real.sqrt U)<(z.2:ℝ) :=
    lt_of_not_ge (fun HH=>not_le_of_gt hCut (Nat.le_floor HH))
  have hMQ : (m:ℝ)*(z.2:ℝ)≤2*(X:ℝ) := by
    have H : m*z.2≤2*X := by rw [hEq]; omega
    exact_mod_cast H
  have hMExp : (m:ℝ)≤2*Real.exp (Real.sqrt U) := by
    have HH := (mul_le_mul_of_nonneg_left hLX.le (Nat.cast_nonneg m)).trans hMQ
    have hX₀ : (0:ℝ)<X := by exact_mod_cast hX
    have HE : Real.exp (-Real.sqrt U)*Real.exp (Real.sqrt U)=1 := by
      rw [←Real.exp_add,neg_add_cancel,Real.exp_zero]
    have H := mul_le_mul_of_nonneg_right HH (Real.exp_pos (Real.sqrt U)).le
    have Hr : (m:ℝ)*(↑X*Real.exp (-Real.sqrt U))*Real.exp (Real.sqrt U)=m*(X:ℝ) := by
      calc
        _ = (m:ℝ)*(X:ℝ)*(Real.exp (-Real.sqrt U)*Real.exp (Real.sqrt U)) := by ring
        _ = _ := by rw [HE,mul_one]
    rw [Hr] at H
    exact (le_of_mul_le_mul_right (show (m:ℝ)*X≤(2*Real.exp (Real.sqrt U))*X by
      linarith only [H,show 2*(X:ℝ)*Real.exp (Real.sqrt U)=(2*Real.exp (Real.sqrt U))*X by ring]) hX₀)
  have hCover := pratt_label_actual_boundary_modulus X z.1 z.2 m hp₁ hp₂ hq.one_lt hm₁ hEq
  obtain ⟨hQ,hQ₁,hQ₂,hM₁,hM₂⟩:=hCover
  exact ⟨Nat.log 2 (m-1),
    pratt_label_boundary_actual_multiplier_in_shells B U hU₂ (by linarith) m hm₁ hLarge hMExp,
    Nat.log 2 (z.2-1),hQ,hQ₁,hQ₂,hM₁,hM₂⟩

#print axioms pratt_label_centered_boundary_large_multipliers
end
end Pratt
