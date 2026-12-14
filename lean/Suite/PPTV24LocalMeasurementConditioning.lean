import Suite.PPTV22PrepareSeparable

namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators ComplexOrder Kronecker
noncomputable section
variable {A B U V : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
variable [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
local notation "X" => Matrix ((A×U)×(B×V)) ((A×U)×(B×V)) ℂ
local notation "Y" => Matrix (U×V) (U×V) ℂ

def measureRest (E : Matrix A A ℂ) (F : Matrix B B ℂ) (D : X) : Y :=
  fun i j => ∑ a' : A,∑ a : A,∑ b' : B,∑ b : B, E a' a*F b' b*D ((a,i.1),(b,i.2)) ((a',j.1),(b',j.2))

def measureRestLinear (E : Matrix A A ℂ) (F : Matrix B B ℂ) : X→ₗ[ℂ]Y where
  toFun D := measureRest E F D
  map_add' D D' := by
    ext i j
    simp [measureRest,Matrix.add_apply,mul_add,Finset.sum_add_distrib]
  map_smul' c D := by
    ext i j
    simp [measureRest,Matrix.smul_apply,smul_eq_mul,mul_assoc,mul_left_comm,Finset.mul_sum]

def measuredPureLocal {C W : Type} [Fintype C] (E : Matrix C C ℂ) (ψ : C×W→ℂ) :
    Matrix W W ℂ :=
  let P : Matrix W C ℂ := fun u c => ψ (c,u)
  P * Eᵀ * Pᴴ

theorem measuredPureLocal_psd {C W : Type} [Fintype C] [Fintype W] [DecidableEq C] [DecidableEq W]
    (E : Matrix C C ℂ) (p : E.PosSemidef) (ψ : C×W→ℂ) :
    (measuredPureLocal E ψ).PosSemidef :=
  p.transpose.mul_mul_conjTranspose_same _

theorem measureRest_product_pure_exact (E : Matrix A A ℂ) (F : Matrix B B ℂ)
    (ψ : A×U→ℂ) (ϕ : B×V→ℂ) :
    measureRest E F (pairOuter (prodVec ψ ϕ) (prodVec ψ ϕ)) =
      measuredPureLocal E ψ⊗ₖmeasuredPureLocal F ϕ := by
  ext i j
  simp only [measureRest,measuredPureLocal,pairOuter,prodVec,star_mul',Matrix.mul_apply,
    Matrix.kroneckerMap_apply,Matrix.conjTranspose_apply,Matrix.transpose_apply]
  simp_rw [Finset.sum_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a' _
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b' _
  apply Finset.sum_congr rfl
  intro b _
  ring

theorem local_conditioning_preserves_separable (E : Matrix A A ℂ) (F : Matrix B B ℂ)
    (e : E.PosSemidef) (f : F.PosSemidef) (D : X) (d : productSeparable D) :
    productSeparable (measureRest E F D) := by
  obtain ⟨n,a,b,w,hw,rfl⟩ := d
  change productSeparable (measureRestLinear E F (∑ j,(w j:ℂ)•pairOuter (prodVec (a j) (b j)) (prodVec (a j) (b j))))
  rw [map_sum]
  apply productSeparable_sum_finite
  intro k _
  rw [map_smul]
  change productSeparable ((w k:ℂ)•measureRest E F (pairOuter (prodVec (a k) (b k)) (prodVec (a k) (b k))))
  rw [measureRest_product_pure_exact]
  exact productSeparable_nonneg_smul _ (psd_kronecker_productSeparable _ _
      (measuredPureLocal_psd E e (a k)) (measuredPureLocal_psd F f (b k))) _ (hw k)

theorem local_conditioning_trace_is_product_rule (E : Matrix A A ℂ) (F : Matrix B B ℂ) (D : X) :
    (measureRest E F D).trace =
    ∑ i : U,∑ j : V,∑ a' : A,∑ a : A,∑ b' : B,∑ b : B, E a' a*F b' b*D ((a,i),(b,j)) ((a',i),(b',j)) := by
  simp [Matrix.trace,Matrix.diag_apply,Fintype.sum_prod_type,measureRest]

#print axioms local_conditioning_preserves_separable
end
end LeanSuite.PPTSlot
