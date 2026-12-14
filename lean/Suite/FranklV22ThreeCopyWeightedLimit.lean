import Suite.FranklV22ThreeCopyCapLimit
import Suite.FranklV22ShiftConditionalAssembly

namespace FranklV22ThreeCopyWeightedLimit
open Filter FranklV22ThreeCopyFlagArithmetic
open scoped Topology

/-- Exact passage from the actual four normalized experiments to the
THREE-COPY flagged envelope. The finite lower comparison and four
branch-wise entropy upper bounds are explicit hypotheses. -/
theorem flagged_envelope_limit
    (a H I C₂ C₃ M : ℝ) (ha : 0<a)
    (Z W Q₂ Q₃ eZ eW e₂ e₃ : ℕ→ℝ)
    (hZ0 : Tendsto eZ atTop (𝓝 0)) (hW0 : Tendsto eW atTop (𝓝 0))
    (h₂0 : Tendsto e₂ atTop (𝓝 0)) (h₃0 : Tendsto e₃ atTop (𝓝 0))
    (hL : ∀ k,D*(1+g)*a*H≤b*Z k+d*W k+w*Q₂ k+(1-w)*Q₃ k)
    (hZ : ∀ k,Z k≤a^2*I+2*a*(1-a)*H+eZ k)
    (hW : ∀ k,W k≤a*C₂+eW k)
    (h₂ : ∀ k,Q₂ k≤a^2*C₂+2*a*(1-a)*(1-1/4)*H+e₂ k)
    (h₃ : ∀ k,Q₃ k≤a^2*C₃+2*a*(1-a)*(1-1/8)*H+e₃ k)
    (hIM : I≤M) (h₂M : C₂≤M) (h₃M : C₃≤M) :
    (1+(D*g-(b+1-2*q)*(1-a))/(a*(b+1)+d))*H≤M := by
  let zmax := a^2*I+2*a*(1-a)*H
  let wmax := a*C₂
  let t₂ := a^2*C₂+2*a*(1-a)*(1-1/4)*H
  let t₃ := a^2*C₃+2*a*(1-a)*(1-1/8)*H
  let R := b*zmax+d*wmax+w*t₂+(1-w)*t₃
  let err := fun k => b*eZ k+d*eW k+w*e₂ k+(1-w)*e₃ k
  have herr : Tendsto err atTop (𝓝 0) := by
    have hh := (((hZ0.const_mul b).add (hW0.const_mul d)).add (h₂0.const_mul w)).add (h₃0.const_mul (1-w))
    simpa only [mul_zero,add_zero] using hh
  have hUp : Tendsto (fun k => R+err k) atTop (𝓝 R) := by
    simpa only [add_zero] using (tendsto_const_nhds (x:=R)).add herr
  have hb : 0≤b := by norm_num [b]
  have hd : 0≤d := by norm_num [d]
  have hw : 0≤w := by norm_num [w]
  have hw' : 0≤1-w := by norm_num [w]
  have hBound : D*(1+g)*a*H≤R := by
    apply le_of_tendsto_of_tendsto tendsto_const_nhds hUp
    apply Eventually.of_forall
    intro k
    have h := add_le_add (add_le_add (add_le_add
      (mul_le_mul_of_nonneg_left (hZ k) hb) (mul_le_mul_of_nonneg_left (hW k) hd))
      (mul_le_mul_of_nonneg_left (h₂ k) hw)) (mul_le_mul_of_nonneg_left (h₃ k) hw')
    exact (hL k).trans (h.trans_eq (by dsimp [R,zmax,wmax,t₂,t₃,err]; ring))
  apply maximum_from_weighted ha hIM h₂M h₃M
  apply weightedFlag ha
  have hEq :
      R=b*(a^2*I+2*a*(1-a)*H)+d*a*C₂+w*(a^2*C₂+2*a*(1-a)*(1-1/4)*H)+
      (1-w)*(a^2*C₃+2*a*(1-a)*(1-1/8)*H) := by dsimp [R,zmax,wmax,t₂,t₃]; ring
  exact hBound.trans_eq hEq

end FranklV22ThreeCopyWeightedLimit
#print axioms FranklV22ThreeCopyWeightedLimit.flagged_envelope_limit
