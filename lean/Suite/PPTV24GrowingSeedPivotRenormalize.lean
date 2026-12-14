import Suite.PPTV24GrowingSeedFullParameterChart
namespace LeanSuite.PPTSlot
open scoped BigOperators
noncomputable section
variable {B : Type} [Fintype B] [DecidableEq B]
local notation "E" => ℂ × ℂ × ℂ × (B→ℂ)

def seedPivotRenormalize (k : B) (x : E) : E :=
  (x.1,x.2.1,x.2.2.1, (x.2.2.2 k)⁻¹ • x.2.2.2)

theorem seed_pivot_renormalize_chart (d s : B→ℂ) (i j : B) (x : E) (h : ℂ)
    (p : seedFullParameterChart d i (s,x)=(h,0,0,0)) (yj : x.2.2.2 j≠0) :
    seedFullParameterChart d j (s,seedPivotRenormalize j x)=(h,0,0,0) := by
  let y := x.2.2.2
  let c := (y j)⁻¹
  have hx : x.1=h := congrArg Prod.fst p
  have bot : (∑ k,(x.2.2.1-s k)*y k)=0 :=
    congrArg (fun q : E=>q.2.2.1) p
  have top (k : B) : (x.2.1+x.2.2.1*d k+(d k)^2)*y k +
      x.1*(∑ l,seedComplexOff d s k l*y l)=0 :=
    congrArg (fun q : E=>q.2.2.2 k) p
  refine Prod.ext hx (Prod.ext ?_ (Prod.ext ?_ ?_))
  · change c*y j-1=0
    exact sub_eq_zero.mpr (inv_mul_cancel₀ yj)
  · change (∑ k,(x.2.2.1-s k)*(c*y k))=0
    calc
      _ = c * (∑ k,(x.2.2.1-s k)*y k) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun k _=>by ring)
      _ = 0 := by rw [bot,mul_zero]
  · funext k
    change (x.2.1+x.2.2.1*d k+(d k)^2)*(c*y k) +
      x.1*(∑ l,seedComplexOff d s k l*(c*y l))=0
    have e : (∑ l,seedComplexOff d s k l*(c*y l))=
        c * (∑ l,seedComplexOff d s k l*y l) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun l _=>by ring)
    rw [e]
    calc
      _ = c * ((x.2.1+x.2.2.1*d k+(d k)^2)*y k+
        x.1*(∑ l,seedComplexOff d s k l*y l)) := by ring
      _ = 0 := by rw [top k,mul_zero]

theorem seed_pivot_renormalize_back (i j : B) (x : E)
    (i1 : x.2.2.2 i=1) (j0 : x.2.2.2 j≠0) :
    seedPivotRenormalize i (seedPivotRenormalize j x)=x := by
  refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl ?_))
  funext k
  change ((x.2.2.2 j)⁻¹*x.2.2.2 i)⁻¹*((x.2.2.2 j)⁻¹*x.2.2.2 k)=x.2.2.2 k
  rw [i1,mul_one,inv_inv,←mul_assoc,mul_inv_cancel₀ j0,one_mul]

#print axioms seed_pivot_renormalize_chart
#print axioms seed_pivot_renormalize_back
end
end LeanSuite.PPTSlot
