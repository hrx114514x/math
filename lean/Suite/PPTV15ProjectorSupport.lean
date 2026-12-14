import Suite.PPTV15BlockForm

namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators ComplexOrder
noncomputable section

section generic
variable {D : Type} [Fintype D]
local notation "W" => D → ℂ
local notation "M" => Matrix D D ℂ

theorem pairOuter_left (P : M) (a b : W) : P*pairOuter a b=pairOuter (P*ᵥa) b := by
  ext i j
  change (∑ k, P i k*(a k*star (b j)))=(∑ k,P i k*a k)*star (b j)
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl (fun k _ => by ring)

theorem pairOuter_conjTranspose (a b : W) : (pairOuter a b)ᴴ=pairOuter b a := by
  ext i j
  simp [Matrix.conjTranspose_apply,pairOuter,mul_comm]

theorem pairOuter_right (P : M) (h : P.IsHermitian) (a b : W) :
    pairOuter a b*P=pairOuter a (P*ᵥb) := by
  have e := congrArg Matrix.conjTranspose (pairOuter_left P b a)
  simpa only [Matrix.conjTranspose_mul,(show Pᴴ=P from h),pairOuter_conjTranspose] using e

theorem pairOuter_supported (P : M) (h : P.IsHermitian) (a b : W)
    (ha : P*ᵥa=a) (hb : P*ᵥb=b) :
    P*pairOuter a b*P=pairOuter a b := by
  rw [pairOuter_left,ha,pairOuter_right P h,hb]

theorem support_finite_sum {I : Type} (s : Finset I) (P : M) (X : I→M)
    (h : ∀ i∈s, P*X i*P=X i) : P*(∑ i∈s, X i)*P=(∑ i∈s, X i) := by
  simp_rw [Matrix.mul_sum,Matrix.sum_mul]
  exact Finset.sum_congr rfl h

theorem support_smul (P B : M) (h : P*B*P=B) (c : ℂ) : P*(c•B)*P=c•B := by
  rw [Matrix.mul_smul,smul_mul_assoc,h]
end generic

section labels
variable {L D : Type} [Fintype L] [Fintype D] [DecidableEq L]
local notation "W" => D → ℂ
local notation "M" => Matrix (L×D) (L×D) ℂ

theorem actualSymBlock_supported (P : M) (hP : P.IsHermitian) (a b : L) (u v : W)
    (hu1 : P*ᵥplaceLabel a u=placeLabel a u) (hu2 : P*ᵥplaceLabel b u=placeLabel b u)
    (hv1 : P*ᵥplaceLabel a v=placeLabel a v) (hv2 : P*ᵥplaceLabel b v=placeLabel b v) :
    P*actualSymBlock a b u v*P=actualSymBlock a b u v := by
  unfold actualSymBlock
  apply support_smul
  rw [Matrix.mul_add,Matrix.add_mul,pairOuter_supported P hP _ _ hu1 hv2,
    pairOuter_supported P hP _ _ hv1 hu2]

#print axioms actualSymBlock_supported
end labels
end
end LeanSuite.PPTSlot
