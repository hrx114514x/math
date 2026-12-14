import Suite.PPTV24GrowingSeedCollisionCurve
namespace LeanSuite.PPTSlot
open scoped BigOperators Topology
noncomputable section
variable {B : Type} [Fintype B] [DecidableEq B]
local notation "E" => ℂ × ℂ × ℂ × (B→ℂ)

theorem seed_complex_hzero_singleton (d s : B→ℂ) (i : B) :
    seedCollisionPivotMap d s (seedComplexOff d s) i 1
      ((0,-s i*d i-(d i)^2,s i,Pi.single i 1):E)=(s i,0,0,0) := by
  have top (k : B) : (-s i*d i-(d i)^2+s i*d k+(d k)^2)*(Pi.single i 1:B→ℂ) k=0 := by
    by_cases ki : k=i
    · subst k; simp; ring
    · simp [ki,Pi.single_apply]
  have bot : (∑ k,(s i-s k)*(Pi.single i 1:B→ℂ) k)=0 := by
    simp [Pi.single_apply,mul_ite,Finset.sum_ite_eq',Finset.sum_ite_eq]
  refine Prod.ext rfl (Prod.ext (by simp [seedCollisionPivotMap]) (Prod.ext bot ?_))
  funext k
  simpa only [seedCollisionPivotMap,zero_mul,add_zero,Pi.zero_apply] using top k

theorem seed_complex_hzero_pair (d s : B→ℂ) (i j : B) (ij : i≠j)
    (nj : -(d i+d j)-s j≠0) :
    let t := -(d i+d j)
    let z := d i*d j
    let y : B→ℂ := Pi.single i 1+Pi.single j (-(t-s i)/(t-s j))
    seedCollisionPivotMap d s (seedComplexOff d s) i 1 ((0,z,t,y):E)=(t,0,0,0) := by
  dsimp only
  let t := -(d i+d j)
  let z := d i*d j
  let y : B→ℂ := Pi.single i 1+Pi.single j (-(t-s i)/(t-s j))
  have top (k : B) : (z+t*d k+(d k)^2)*y k=0 := by
    rw [show z+t*d k+(d k)^2=(d k-d i)*(d k-d j) by dsimp [z,t]; ring]
    by_cases ki : k=i <;> by_cases kj : k=j <;> simp [y,ki,kj,Pi.single_apply]
  have bot : (∑ k,(t-s k)*y k)=0 := by
    simp [y,Pi.single_apply,mul_add,Finset.sum_add_distrib,mul_ite,Finset.sum_ite_eq',Finset.sum_ite_eq]
    field_simp [show t-s j≠0 from nj]
  change seedCollisionPivotMap d s (seedComplexOff d s) i 1 ((0,z,t,y):E)=(t,0,0,0)
  refine Prod.ext rfl (Prod.ext (by simp [seedCollisionPivotMap,y,Pi.single_apply,ij]) (Prod.ext bot ?_))
  funext k
  simpa only [seedCollisionPivotMap,zero_mul,add_zero,Pi.zero_apply] using top k

#print axioms seed_complex_hzero_singleton
#print axioms seed_complex_hzero_pair
end
end LeanSuite.PPTSlot
