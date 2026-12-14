import Suite.PPTV24GrowingSeedBaseDeterminants
import Suite.PPTV24GrowingSeedHzeroLabeledPath
namespace LeanSuite.PPTSlot
open Filter Matrix
open scoped Topology BigOperators Matrix
noncomputable section
set_option maxHeartbeats 1300000
variable {B : Type} [Fintype B] [LinearOrder B]
local notation "E" => ℂ × ℂ × ℂ × (B→ℂ)
local notation "F" => (Sym2 B→E)

theorem seed_analyticAt_matrix_determinant {ι S : Type} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup S] [NormedSpace ℂ S] (M : S→Matrix ι ι ℂ) (p : S)
    (hM : ∀ i j,AnalyticAt ℂ (fun s=>M s i j) p) :
    AnalyticAt ℂ (fun s=>(M s).det) p := by
  simp only [Matrix.det_apply']
  exact Finset.univ.analyticAt_sum (fun σ _=>analyticAt_const.mul
    (Finset.univ.analyticAt_prod (fun j _=>hM (σ j) j)))

def seedFamilyAliceDet (q : Fin 3→Sym2 B) (Y : F) : ℂ :=
  (Matrix.of (fun r j => ![(Y (q j)).2.1,(Y (q j)).2.2.1,(1:ℂ)] r)).det
def seedFamilyBobDet (q : B→Sym2 B) (Y : F) : ℂ :=
  (Matrix.of (fun r j => (Y (q j)).2.2.2 r)).det

theorem seed_family_alice_det_analytic (q : Fin 3→Sym2 B) (Y : F) :
    AnalyticAt ℂ (seedFamilyAliceDet q) Y := by
  apply seed_analyticAt_matrix_determinant
  intro i j
  let p : F→L[ℂ]E := ContinuousLinearMap.proj (q j)
  let z : F→L[ℂ]ℂ := (ContinuousLinearMap.fst ℂ ℂ _).comp
    ((ContinuousLinearMap.snd ℂ ℂ _).comp p)
  let t : F→L[ℂ]ℂ := (ContinuousLinearMap.fst ℂ ℂ _).comp
    ((ContinuousLinearMap.snd ℂ ℂ _).comp ((ContinuousLinearMap.snd ℂ ℂ _).comp p))
  fin_cases i
  · exact z.analyticAt Y
  · exact t.analyticAt Y
  · exact analyticAt_const

theorem seed_family_bob_det_analytic (q : B→Sym2 B) (Y : F) :
    AnalyticAt ℂ (seedFamilyBobDet q) Y := by
  apply seed_analyticAt_matrix_determinant
  intro i j
  let p : F→L[ℂ]E := ContinuousLinearMap.proj (q j)
  let b : F→L[ℂ]ℂ := (ContinuousLinearMap.proj i).comp
    ((ContinuousLinearMap.snd ℂ ℂ _).comp ((ContinuousLinearMap.snd ℂ ℂ _).comp
      ((ContinuousLinearMap.snd ℂ ℂ _).comp p)))
  exact b.analyticAt Y

theorem seed_hzero_base_singleton_value (d : B→ℝ) (i k : B) :
    seedHzeroLabeledLift d i (Sym2.mk (k,k)) (d i:ℂ)=
      (0,-2*(d k:ℂ)^2,(d k:ℂ),Pi.single k 1) := by
  have ik : seedSymInf (Sym2.mk (k,k))=k := by change min k k=k; exact min_self _
  have sk : seedSymSup (Sym2.mk (k,k))=k := by change max k k=k; exact max_self _
  have dK : seedHzeroMove d i (d i:ℂ) k=(d k:ℂ) := by
    by_cases h : k=i
    · subst k; simp [seedHzeroMove]
    · simp [seedHzeroMove,Function.update_of_ne h]
  simp only [seedHzeroLabeledLift,ik,sk,dK,if_true]
  congr 2
  ring

theorem seed_bob_singleton_basis_det (d : B→ℝ) (i : B) :
    seedFamilyBobDet (fun k=>Sym2.mk (k,k)) (fun Q=>seedHzeroLabeledLift d i Q (d i:ℂ))=1 := by
  unfold seedFamilyBobDet
  have e : (Matrix.of fun r j : B => (seedHzeroLabeledLift d i (Sym2.mk (j,j)) (d i:ℂ)).2.2.2 r)=
      (1:Matrix B B ℂ) := by
    ext r j
    by_cases h : r=j
    · subst j; simp [seed_hzero_base_singleton_value,Pi.single_apply]
    · simp [seed_hzero_base_singleton_value,Pi.single_apply,h]
  rw [e,Matrix.det_one]

theorem seed_alice_singleton_triple_det (d : B→ℝ) (hd : Function.Injective d)
    (i : B) (k : Fin 3↪B) :
    seedFamilyAliceDet (fun t=>Sym2.mk (k t,k t)) (fun Q=>seedHzeroLabeledLift d i Q (d i:ℂ))≠0 := by
  let r (a : Fin 3) := (d (k a):ℂ)
  have re : Function.Injective r := fun _ _ e=>k.injective (hd (Complex.ofReal_injective e))
  unfold seedFamilyAliceDet
  have e : (Matrix.of fun a j => ![(seedHzeroLabeledLift d i (Sym2.mk (k j,k j)) (d i:ℂ)).2.1,
      (seedHzeroLabeledLift d i (Sym2.mk (k j,k j)) (d i:ℂ)).2.2.1,(1:ℂ)] a)=
      seedSingletonTriple (r 0) (r 1) (r 2) := by
    ext a j
    fin_cases a <;> fin_cases j <;> simp [r,seed_hzero_base_singleton_value,seedSingletonTriple]
  rw [e]
  exact seedSingletonTriple_det_nonzero _ _ _ (fun e=>(by decide : (0:Fin 3)≠1) (re e))
    (fun e=>(by decide : (0:Fin 3)≠2) (re e)) (fun e=>(by decide : (1:Fin 3)≠2) (re e))

#print axioms seed_family_alice_det_analytic
#print axioms seed_family_bob_det_analytic
#print axioms seed_bob_singleton_basis_det
#print axioms seed_alice_singleton_triple_det
end
end LeanSuite.PPTSlot
