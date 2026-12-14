import Suite.PPTV24SiteProductMaskApply
namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators ComplexOrder
noncomputable section
variable {I A R : Type} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A] [Nonempty A]
 [Fintype R] [DecidableEq R]
local notation "M" => Matrix A A ℂ
local notation "L" => M→ₗ[ℂ]M
local notation "H" => Matrix (R×(I→A)) (R×(I→A)) ℂ

theorem siteProductReset_apply (u : ℝ) (X : H) :
    amplifiedEndo (siteProductMap (I:=I) (fun _=>(siteResetChannel u : L))) X =
      siteResetMixture u X := by
  have E (bits : I→Bool) : (fun i=>if bits i then (LinearMap.id:L) else depolarizeMap)=
      (fun i=>if i∈retained bits Finset.univ then (LinearMap.id:L) else depolarizeMap) := by
    funext i
    simp [retained]
  have h (bits : I→Bool) := siteProductMask_apply (retained bits Finset.univ) X
  ext p q
  let K (bits : I→Bool) := siteProductChoi (fun i=>if bits i then (LinearMap.id:L) else depolarizeMap)
  let C := siteProductChoi (I:=I) (fun _=>(siteResetChannel u : L))
  change (∑ a,∑ b,X (p.1,a) (q.1,b)*C (a,p.2) (b,q.2))=
    (siteResetMixture u X) p q
  unfold C
  rw [siteProductChoi_reset_expand]
  simp only [siteResetMixture,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,Finset.mul_sum]
  have Hx (bits : I→Bool) :
      siteResetMask (retained bits Finset.univ) X p q=
        ∑ a,∑ b,X (p.1,a) (q.1,b)*K bits (a,p.2) (b,q.2) := by
    rw [←h bits]
    have := E bits
    unfold K
    simp only [this]
    rfl
  simp only [Hx,Finset.mul_sum]
  let F (a b : I→A) (bits : I→Bool) :=
    (retainProb u bits:ℂ)* (X (p.1,a) (q.1,b)*K bits (a,p.2) (b,q.2))
  have reorder (a b : I→A) (bits : I→Bool) :
      X (p.1,a) (q.1,b)*((retainProb u bits:ℂ)*K bits (a,p.2) (b,q.2))=F a b bits := by
    dsimp [F]
    ac_rfl
  change (∑ a,∑ b,∑ bits : I→Bool,
    X (p.1,a) (q.1,b)*((retainProb u bits:ℂ)*K bits (a,p.2) (b,q.2)))=
      ∑ bits,∑ a,∑ b,F a b bits
  simp_rw [reorder]
  have aux (a : I→A) : (∑ b,∑ bits,F a b bits)=∑ bits,∑ b,F a b bits := Finset.sum_comm
  simp_rw [aux]
  exact Finset.sum_comm

#print axioms siteProductReset_apply
end
end LeanSuite.PPTSlot
