import Suite.PrattResumeAttachBoundedExponent
import Suite.PrattResumeResidueCounting

namespace Pratt
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 1200000

/-- The manuscript's actual bounded-first moment and affine sieve, per
    residue: once the sum of local tuple weights and the distinct-first
    lower moment are supplied, the exceptional root count follows with
    no unproved analytic inequality. -/
theorem pratt_attach_bounded_incidence {X : Type*} (D : Finset X)
    (Q j k : ℕ) (F E C θ : ℝ)
    (a b : X→Fin ((j+1)*k+1)→ℕ) (w : X→ℝ)
    (hQ : Real.exp (10000+Real.exp 2)≤(Q:ℝ))
    (hKQ : 100000*(((j+1)*k+1:ℕ):ℝ)*Real.log (Real.log (Q:ℝ))≤Real.log (Q:ℝ))
    (hF : 1≤F) (hE : 1≤E) (hC : 1≤C) (hθ : 0≤θ) (hθ₁ : θ≤1)
    (hSmall : (2048*F*E*C)*θ≤Real.exp (-2))
    (hRate : ((10000*Real.exp 12)*(((j+1)*k+1:ℕ):ℝ)*Real.log (Real.log (Q:ℝ)))/
      Real.log (Q:ℝ)≤θ)
    (hw : ∀ d∈D,0≤w d)
    (hA : ∀ d∈D,∀ i,0<a d i)
    (hD : ∀ d∈D,∀ i j,i≠j→a d i*b d j≠a d j*b d i)
    (hCoeff : ∀ d∈D,∀ i,
      (a d i:ℝ)≤Real.exp ((Real.log (Q:ℝ))^3) ∧
      (b d i:ℝ)≤Real.exp ((Real.log (Q:ℝ))^3))
    (r : ZMod (pratt_base_modulus (Real.log (Q:ℝ))))
    (Bad : Finset ℕ) (hBad : Bad⊆Finset.range Q)
    (hSum : ∑ d∈D,w d≤((F*E^j)*C^(j+1))^k)
    (hLower : ∀ x∈Bad,(1/(512*((j+1:ℕ):ℝ)^2))^k≤∑ d∈D,
      if ((Q+1+x:ℕ):ZMod (pratt_base_modulus (Real.log (Q:ℝ))))=r ∧
        ∀ i,(a d i*(Q+1+x)+b d i).Prime then w d else 0) :
    (Bad.card:ℝ) ≤ 2*((Q:ℝ)/(pratt_base_modulus (Real.log (Q:ℝ)):ℝ))*
      Real.exp (-2*(((j+1)*k:ℕ):ℝ)) := by
  classical
  let S := (j+1)*k
  let N := (j+1)*k+1
  let u := Real.log (Real.log (Q:ℝ))
  let v := Real.log (Q:ℝ)
  let q := (Q:ℝ)/(pratt_base_modulus v:ℝ)
  let R := ((10000*Real.exp 12)*(N:ℝ)*u)/v
  let δ := 512*((j+1:ℕ):ℝ)^2
  have hv : 0<v := by
    have H := Real.log_le_log (Real.exp_pos _) hQ
    rw [Real.log_exp] at H
    have H' := Real.exp_pos 2
    change _≤v at H
    linarith
  have hu : 0≤u := by
    have H := Real.log_le_log (Real.exp_pos _) hQ
    rw [Real.log_exp] at H
    have H' := Real.exp_pos 2
    exact Real.log_nonneg (by change 1≤Real.log (Q:ℝ); linarith)
  have hq : 0≤q := by
    unfold q
    exact div_nonneg (by positivity) (by exact_mod_cast (pratt_base_modulus_pos v).le)
  have hδ : 0<δ := by unfold δ; positivity
  have H := pratt_affine_weighted_incidence D Q (fun _=>N) a b w hQ
    (fun _ _=>Nat.succ_pos _) (fun _ _=>hKQ) hw hA hD hCoeff r Bad hBad
    ((1/δ)^k) (by positivity) hLower
  change (Bad.card:ℝ)*(1/δ)^k≤2*q*(∑ d∈D,w d*R^N) at H
  rw [←Finset.sum_mul] at H
  have HA : (Bad.card:ℝ)*(1/δ)^k≤2*q*(((F*E^j)*C^(j+1))^k*θ^N) := by
    apply H.trans
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact mul_le_mul hSum (pow_le_pow_left₀ (show 0≤R by unfold R; positivity) hRate _)
      (by unfold R; positivity) (by positivity)
  have HB : (Bad.card:ℝ)≤ 2*q*(((F*E^j)*C^(j+1))^k*θ^N)*(δ^k) := by
    have HE := mul_le_mul_of_nonneg_right HA (pow_nonneg hδ.le k)
    have hE₀ : (Bad.card:ℝ)*(1/δ)^k*δ^k=(Bad.card:ℝ) := by
      rw [mul_assoc,←mul_pow,one_div_mul_cancel hδ.ne',one_pow,mul_one]
    rwa [hE₀] at HE
  calc
    _ ≤ 2*q*(((F*E^j)*C^(j+1))^k*θ^N)*(δ^k) := HB
    _ = 2*q*((512*(F*E^j)*C^(j+1)*((j+1:ℕ):ℝ)^2)^k*θ^(S+1)) := by
      have HE : ((F*E^j)*C^(j+1))*δ=512*(F*E^j)*C^(j+1)*((j+1:ℕ):ℝ)^2 := by unfold δ; ring
      rw [←HE,←show N=S+1 by rfl]
      simp only [mul_pow]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pratt_attach_bounded_exponent F E C θ j k hF hE hC hθ hθ₁ hSmall)
      (by positivity)

#print axioms pratt_attach_bounded_incidence
end
end Pratt
