import Suite.PPTV24GrowingSeedAnalyticInverse
import Suite.PPTV24GrowingSeedCollisionCurve
namespace LeanSuite.PPTSlot
open scoped BigOperators Topology
open Filter
noncomputable section
set_option maxHeartbeats 1600000
variable {B : Type} [Fintype B] [DecidableEq B]
local notation "E" => ℂ × ℂ × ℂ × (B→ℂ)
local notation "S" => (ℂ × E)

def seedMoveCoordinate (s : B→ℂ) (i : B) (a : ℂ) : B→ℂ :=
  s + a•(Pi.single i (1:ℂ):B→ℂ)

def seedMoveCorrection (d : B→ℂ) (i : B) (p : E) : E :=
  (0,0,-p.2.2.2 i,fun k=>p.1*(∑ j,seedComplexOff d (Pi.single i 1) k j*p.2.2.2 j))

def seedTwoParameterChart (d s : B→ℂ) (i : B) (x : S) : S :=
  (x.1,seedCollisionPivotMap d s (seedComplexOff d s) i 1 x.2 + x.1•seedMoveCorrection d i x.2)

theorem seedMove_off_linear (d s : B→ℂ) (i k l : B) (a : ℂ) :
    seedComplexOff d (seedMoveCoordinate s i a) k l =
      seedComplexOff d s k l+a*seedComplexOff d (Pi.single i 1) k l := by
  by_cases kl : k=l
  · simp [seedComplexOff,kl]
  · simp only [seedComplexOff,kl,if_false,seedMoveCoordinate,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    rw [←mul_div_assoc,←add_div]
    congr 1
    ring

theorem seedTwoParameterChart_actual (d s : B→ℂ) (i : B) (a : ℂ) (p : E) :
    seedTwoParameterChart d s i (a,p)=
      (a,seedCollisionPivotMap d (seedMoveCoordinate s i a)
        (seedComplexOff d (seedMoveCoordinate s i a)) i 1 p) := by
  refine Prod.ext rfl (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)))
  · simp [seedTwoParameterChart,seedCollisionPivotMap,seedMoveCorrection]
  · simp [seedTwoParameterChart,seedCollisionPivotMap,seedMoveCorrection]
  · change ((∑ j,(p.2.2.1-s j)*p.2.2.2 j)+a*(-p.2.2.2 i))=
      ∑ j,(p.2.2.1-seedMoveCoordinate s i a j)*p.2.2.2 j
    calc
      _ = (∑ j,(p.2.2.1-s j)*p.2.2.2 j) -
          a*(∑ j,(Pi.single i (1:ℂ):B→ℂ) j*p.2.2.2 j) := by
        simp [Pi.single_apply,ite_mul,Finset.sum_ite_eq',Finset.sum_ite_eq]
        ring
      _ = _ := by
        simp only [seedMoveCoordinate,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
        rw [Finset.mul_sum,←Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro j _
        ring
  · funext k
    change _ + a*(p.1*(∑ j,seedComplexOff d (Pi.single i 1) k j*p.2.2.2 j)) =
      (p.2.1+p.2.2.1*d k+(d k)^2)*p.2.2.2 k+
        p.1*(∑ j,seedComplexOff d (seedMoveCoordinate s i a) k j*p.2.2.2 j)
    simp only [seedCollisionPivotMap,seedMove_off_linear,add_mul,Finset.sum_add_distrib,mul_assoc,←Finset.mul_sum]
    ring

theorem seedMoveCorrection_analytic (d : B→ℂ) (i : B) (p : E) :
    AnalyticAt ℂ (seedMoveCorrection d i) p := by
  let h : E→L[ℂ]ℂ := ContinuousLinearMap.fst ℂ ℂ _
  let yL (j : B) : E→L[ℂ]ℂ := (ContinuousLinearMap.proj j).comp
    ((ContinuousLinearMap.snd ℂ ℂ _).comp
      ((ContinuousLinearMap.snd ℂ ℂ _).comp (ContinuousLinearMap.snd ℂ ℂ _)))
  have k (k : B) : AnalyticAt ℂ (fun p=>h p*(∑ j,seedComplexOff d (Pi.single i 1) k j*yL j p)) p :=
    (h.analyticAt p).mul (Finset.univ.analyticAt_sum (fun j _=>analyticAt_const.mul ((yL j).analyticAt p)))
  exact analyticAt_const.prod (analyticAt_const.prod
    (((yL i).analyticAt p).neg.prod (analyticAt_pi_iff.mpr k)))

theorem seed_two_parameter_inverse_abstract (d s : B→ℂ) (i : B) (p : E)
    (D : E→L[ℂ]E) (df : HasStrictFDerivAt (seedCollisionPivotMap d s (seedComplexOff d s) i 1) D p)
    (di : Function.Injective D)
    (fa : AnalyticAt ℂ (seedCollisionPivotMap d s (seedComplexOff d s) i 1) p) :
    ∃ G : S→S, AnalyticAt ℂ G (seedTwoParameterChart d s i (0,p)) ∧
      G (seedTwoParameterChart d s i (0,p))=(0,p) ∧
      ∀ᶠ y in 𝓝 (seedTwoParameterChart d s i (0,p)), seedTwoParameterChart d s i (G y)=y := by
  let f := seedCollisionPivotMap d s (seedComplexOff d s) i 1
  let j : S := (0,p)
  let fL := ContinuousLinearMap.fst ℂ ℂ E
  let sL := ContinuousLinearMap.snd ℂ ℂ E
  let aCLM := seedMoveCorrection d i
  have ca : AnalyticAt ℂ (fun q : S=>aCLM q.2) j := by
    change AnalyticAt ℂ (aCLM ∘ sL) j
    exact (seedMoveCorrection_analytic d i p).comp (sL.analyticAt j)
  have fca : AnalyticAt ℂ (f ∘ sL) j := fa.comp (sL.analyticAt j)
  have ff : AnalyticAt ℂ (seedTwoParameterChart d s i) j := by
    have hh := (fL.analyticAt j).prod (fca.add ((fL.analyticAt j).smul ca))
    exact hh
  have H := (fL.hasStrictFDerivAt (x:=j)).prodMk
    ((df.comp j (sL.hasStrictFDerivAt (x:=j))).add
      ((fL.hasStrictFDerivAt (x:=j)).smul ca.hasStrictFDerivAt))
  let D' : S→L[ℂ]S := fL.prod (D.comp sL+fL.smulRight (aCLM p))
  have h' : HasStrictFDerivAt (seedTwoParameterChart d s i) D' j := by
    simpa [D',fL,sL,j,aCLM] using H
  have hi : Function.Injective D' := by
    have kk : LinearMap.ker (D':S→ₗ[ℂ]S)=⊥ := by
      rw [LinearMap.ker_eq_bot']
      intro w e
      have e1 : w.1=0 := congrArg Prod.fst e
      have e2 := congrArg Prod.snd e
      have a : D w.2=0 := by simpa [D',fL,sL,e1] using e2
      exact Prod.ext e1 (di (a.trans (D.map_zero).symm))
    exact LinearMap.ker_eq_bot.mp kk
  obtain ⟨e,he,g,gc,gd,g0,ge⟩ := seed_complex_local_inverse_smooth _ j D' h' hi ff
  exact ⟨g,gc,g0,ge⟩

#print axioms seedTwoParameterChart_actual
#print axioms seed_two_parameter_inverse_abstract
end
end LeanSuite.PPTSlot
