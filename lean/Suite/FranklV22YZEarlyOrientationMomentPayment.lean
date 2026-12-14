import Mathlib.Tactic
namespace FranklV22YZEarlyOrientationMomentPayment
open Real Set
open scoped BigOperators

noncomputable def orientMoment (m ρ c₁ c₂ c₃ c₄ u₂ u₃ : ℝ) :=
  -c₁*((1-ρ)*m^2-2*m*u₂+(1+ρ)*u₂^2)-c₂*u₂^2+c₃*u₃^2-c₄*((u₂-m^2)^2/m^2)

noncomputable def moveK (m ρ c₁ c₂ c₄ : ℝ) := (1+ρ)*c₁+c₂+c₄/m^2
noncomputable def moveL (m q ρ c₁ c₂ c₃ c₄ : ℝ) :=
  2*m*c₁-2*((1+ρ)*c₁+c₂)*(m*q)-2*c₄*(m*q-m^2)/m^2+4*c₃*m*q^3

noncomputable def sourceMomentCost (q β v up K L : ℝ) :=
  max 0 (max (2*(K*up-L)/(1-q)) ((K*v+L)/β))

theorem actual_third_moment_lower {ι : Type*} [Fintype ι] (w p : ι→ℝ) (m : ℝ)
    (hm0 : 0<m) (hw : ∀ i,0≤w i) (hp : ∀ i,0≤p i) (hm : ∑ i,w i*p i=m) :
    (∑ i,w i*(p i)^2)^2/m ≤ ∑ i,w i*(p i)^3 := by
  let B := ∑ i,w i*(p i)^2
  have P : 0≤∑ i,w i*p i*(p i-B/m)^2 :=
    Finset.sum_nonneg fun i _=>mul_nonneg (mul_nonneg (hw i) (hp i)) (sq_nonneg _)
  have C (i : ι) : w i*p i*(p i-B/m)^2 =
      w i*(p i)^3-2*(B/m)*(w i*(p i)^2)+(B/m)^2*(w i*p i) := by ring
  simp_rw [C,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,hm] at P
  change 0≤(∑ i,w i*(p i)^3)-2*(B/m)*B+(B/m)^2*m at P
  have E : -2*(B/m)*B+(B/m)^2*m= -B^2/m := by field_simp [hm0.ne']; ring
  change B^2/m ≤ _
  have Pe : (∑ i,w i*(p i)^3)-2*(B/m)*B+(B/m)^2*m=(∑ i,w i*(p i)^3)-B^2/m := by
    linear_combination E
  rw [Pe] at P
  exact sub_nonneg.mp P

theorem original_moment_quadratic_transport (q m ρ c₁ c₂ c₃ c₄ u₂ u₃ : ℝ)
    (q0 : 0≤q) (m0 : 0<m) (U : 0≤u₂) (h₃ : u₂^2/m≤u₃) (c₃0 : 0≤c₃) :
    let δ := u₂-m*q
    let K := moveK m ρ c₁ c₂ c₄
    let L := moveL m q ρ c₁ c₂ c₃ c₄;
    -K*δ^2+L*δ ≤ orientMoment m ρ c₁ c₂ c₃ c₄ u₂ u₃ -
      orientMoment m ρ c₁ c₂ c₃ c₄ (m*q) (m*q^2) := by
  dsimp only
  have B : 0≤(u₂-m*q)^2*(u₂^2+2*u₂*(m*q)+3*(m*q)^2) := by positivity
  have CC : (u₂-m*q)^2*(u₂^2+2*u₂*(m*q)+3*(m*q)^2)=
      u₂^4-((m*q)^4+4*(m*q)^3*(u₂-m*q)) := by ring
  rw [CC] at B
  have C : (m*q)^4+4*(m*q)^3*(u₂-m*q) ≤ u₂^4 := sub_nonneg.mp B
  have D : u₂^4/m^2≤u₃^2 := by
    have N : 0≤u₂^2/m := div_nonneg (sq_nonneg _) m0.le
    have E := pow_le_pow_left₀ N h₃ 2
    exact (show u₂^4/m^2=(u₂^2/m)^2 by ring).trans_le E
  have E := (div_le_div_of_nonneg_right C (sq_nonneg m)).trans D
  have R : ((m*q)^4+4*(m*q)^3*(u₂-m*q))/m^2=(m*q^2)^2+4*m*q^3*(u₂-m*q) := by
    field_simp [m0.ne']
    ring
  rw [R] at E
  have W := mul_le_mul_of_nonneg_left E c₃0
  unfold moveK moveL orientMoment
  linear_combination W

theorem original_two_sided_moment_cost (q β v up K L δ D : ℝ)
    (hq : q<1) (hβ : 0<β) (hK : 0≤K) (hD : 0≤D)
    (hi : δ≤up) (lo : -v≤δ)
    (payU : (1-q)/2*δ≤D) (payL : β*(-δ)≤D) :
    -sourceMomentCost q β v up K L*D ≤ -K*δ^2+L*δ := by
  let P := sourceMomentCost q β v up K L
  have P0 : 0≤P := le_max_left _ _
  have PU : 2*(K*up-L)/(1-q)≤P := (le_max_left _ _).trans (le_max_right _ _)
  have PL : (K*v+L)/β≤P := (le_max_right _ _).trans (le_max_right _ _)
  rcases le_total 0 δ with H|H
  · have E : K*up-L≤P*((1-q)/2) := by
      have Z := (div_le_iff₀ (sub_pos.mpr hq)).1 PU
      linarith
    have M := mul_le_mul_of_nonneg_right E H
    have N := mul_le_mul_of_nonneg_left payU P0
    have O : 0≤K*δ*(up-δ) := mul_nonneg (mul_nonneg hK H) (sub_nonneg.mpr hi)
    nlinarith only [M,N,O]
  · have E : K*v+L≤P*β := (div_le_iff₀ hβ).1 PL
    have M := mul_le_mul_of_nonneg_right E (neg_nonneg.mpr H)
    have N := mul_le_mul_of_nonneg_left payL P0
    have O : 0≤K*(-δ)*(v-(-δ)) := mul_nonneg (mul_nonneg hK (neg_nonneg.mpr H))
      (by linarith)
    nlinarith only [M,N,O]

end FranklV22YZEarlyOrientationMomentPayment
#print axioms FranklV22YZEarlyOrientationMomentPayment.original_moment_quadratic_transport
#print axioms FranklV22YZEarlyOrientationMomentPayment.original_two_sided_moment_cost
