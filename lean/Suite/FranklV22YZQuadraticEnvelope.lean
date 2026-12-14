import Suite.FranklV22ShiftKernel

namespace FranklV22YZQuadraticEnvelope
open Finset
noncomputable section
variable {J : Type*} [Fintype J]

def Q (K : J→J→ℝ) (p q : J→ℝ) : ℝ := ∑ i,∑ j,p i*q j*K i j

theorem bilinear_sub (K : J→J→ℝ) (p q : J→ℝ) :
    Q K (p-q) (p-q)=Q K p p+Q K q q-Q K p q-Q K q p := by
  unfold Q
  simp only [Pi.sub_apply,sub_mul,mul_sub,sum_sub_distrib]
  ring

theorem Q_symm (K : J→J→ℝ) (hK : ∀ i j,K i j=K j i) (p q : J→ℝ) :
    Q K p q=Q K q p := by
  unfold Q
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro i _
  rw [hK i j,mul_comm (p i) (q j)]

/-- Supporting affine tangent for the positive kernel component in
source Lemma 8.31; the exact error is a nonnegative shifted quadratic. -/
theorem positive_kernel_tangent (K : J→J→ℝ) (hK : ∀ i j,K i j=K j i)
    (hp : ∀ u,Q K u u≥0) (p anchor : J→ℝ) :
    2*Q K p anchor-Q K anchor anchor≤Q K p p := by
  have h := hp (p-anchor)
  rw [bilinear_sub,Q_symm K hK anchor p] at h
  linarith only [h]

/-- If K=G+−G−, with G+ PSD, replacing the positive part by its
supporting tangent gives a lower bound for the full quadratic. -/
theorem spectral_envelope (K Gp Gm : J→J→ℝ) (hK : ∀ i j,K i j=Gp i j-Gm i j)
    (hS : ∀ i j,Gp i j=Gp j i) (hp : ∀ u,Q Gp u u≥0) (p anchor : J→ℝ) :
    2*Q Gp p anchor-Q Gp anchor anchor-Q Gm p p≤Q K p p := by
  have h := positive_kernel_tangent Gp hS hp p anchor
  have hh : Q K p p=Q Gp p p-Q Gm p p := by
    unfold Q
    simp only [hK,mul_sub,sum_sub_distrib]
  rw [hh]
  exact sub_le_sub_right h _

end
end FranklV22YZQuadraticEnvelope
#print axioms FranklV22YZQuadraticEnvelope.spectral_envelope
