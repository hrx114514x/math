import Suite.FranklV22YZExteriorActualMenuHistoryCredit
import Suite.FranklV22YZExteriorActualPrefixCountRedundancy
import Suite.FranklV22YZExteriorActualNextPairInformation

namespace FranklV22YZExteriorActualPhysicalOverflowBudget
open Finset Real FranklV22YZLateS30LiteralPrefix FranklV22YZExteriorLiteralConditionalCategory
open FranklV22YZExteriorActualMarkedFactorCharge FranklV22YZExteriorActualMarkedReferenceLaw
open FranklV22YZExteriorActualPhysicalMarkedReceipt FranklV22YZExteriorActualPrefixCountRedundancy
open FranklV22YZExteriorActualNextPairInformation FranklV22YZExteriorReturnedPoolProjection
open scoped BigOperators
open Classical
variable {S I J K A P : Type*} [Fintype S] [Fintype I] [Fintype J] [Fintype K] [Fintype A] [Fintype P]

theorem sum_common_feature_inj (p : S→ℝ) (obs : S→I) (g : I→J)
    (F : J→ℝ) :
    (∑ y,commonMass p (g ∘ obs) y*F y)=∑ x,commonMass p obs x*F (g x) := by
  classical
  unfold commonMass commonJoint
  simp_rw [sum_mul]
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro a _
  rw [sum_eq_single (g (obs a)),sum_eq_single (obs a)]
  · simp
  · intro x _ X
    simp [Ne.symm X]
  · simp
  · intro y _ D
    simp [Ne.symm D]
  · simp

theorem weighted_category_entropy_injective_label (p : S→ℝ)
    (obs : S→I) (g : I→J) (G : Function.Injective g) (d : S) (next : S→K) :
    (∑ y,commonMass p (g ∘ obs) y*categoryEntropy (categoryLaw p (g ∘ obs) d next y)) =
      ∑ x,commonMass p obs x*categoryEntropy (categoryLaw p obs d next x) := by
  rw [sum_common_feature_inj]
  apply sum_congr rfl
  intro x _
  unfold categoryLaw
  rw [commonLaw_injective_obs p obs g G]

def invertPair : (Bool×Bool) ≃ (Bool×Bool) where
  toFun b := (!b.1,!b.2)
  invFun b := (!b.1,!b.2)
  left_inv b := by cases b; simp
  right_inv b := by cases b; simp

theorem categoryEntropy_invertPair (p : S→ℝ) (obs : S→I) (d : S)
    (next : S→Bool×Bool) (x : I) :
    categoryEntropy (categoryLaw p obs d (invertPair ∘ next) x)=
    categoryEntropy (categoryLaw p obs d next x) := by
  classical
  unfold categoryEntropy
  congr 1
  rw [←Equiv.sum_comp invertPair]
  apply sum_congr rfl
  intro b _
  have E : (fun a=>(invertPair ∘ next) a=invertPair b)=(fun a=>next a=b) := by
    funext a
    exact propext (invertPair.apply_eq_iff_eq)
  unfold categoryLaw
  rw [E]

/-- Exact original [S5] future receipt information: the bit pair can be
read in presence coordinates, K is literally included with the own pair
of prefixes, and the coarse and fine categories are (C_i^1,T_i)
and (R,C_i^1), respectively. -/
theorem physical_original_source_nu {M N : ℕ} (p : A→ℝ) (p0 : ∀ a,0≤p a) (p1 : ∑ a,p a=1)
    (pre : A→P) (H : A→Fin M→Bool) (X : A→Fin N→Bool) (d : A×A) (i : Fin N)
    (ih : P→Fin M→Bool) (enc : ∀ a,ih (pre a)=H a) :
    let w : A×A→ℝ := fun z=>p z.1*p z.2
    let next := fun z : A×A=>(X z.1 i,X z.2 i)
    let obsCT := fun z : A×A=>(((finiteReceipt H X z).1,pre z.1,pre z.2),(finiteReceipt H X z).2 i)
    let obsRC := fun z : A×A=>(finiteReceipt H X z,((finiteReceipt H X z).1,pre z.1,pre z.2))
    physicalν p pre H X d i =
      (∑ c,commonMass w obsCT c*categoryEntropy (categoryLaw w obsCT d next c))-
      (∑ f,commonMass w obsRC f*categoryEntropy (categoryLaw w obsRC d next f)) := by
  classical
  dsimp only
  let w : A×A→ℝ := fun z=>p z.1*p z.2
  let om := fun a=> !(X a i)
  let co := ownUnionReceipt pre om
  let fn := physicalFine H X pre
  let g : P×P×Bool → ((Fin M→Fin 3)×P×P)×Bool :=
    fun c=>((countPrefix (ih c.1) (ih c.2.1),c.1,c.2.1),c.2.2)
  let f : PhysicalReceipt M N × (P×P)→PhysicalReceipt M N × ((Fin M→Fin 3)×P×P) :=
    fun r=>(r.1,(r.1.1,r.2))
  have GI : Function.Injective g := by
    intro x y E
    exact (congrArg (fun z=>(z.1.2.1,z.1.2.2,z.2)) E)
  have FI : Function.Injective f := by
    intro x y E
    exact (congrArg (fun z=>(z.1,z.2.2)) E)
  have GC : (fun z : A×A=>(((finiteReceipt H X z).1,pre z.1,pre z.2),(finiteReceipt H X z).2 i))=g ∘ co := by
    funext z
    simp only [g,co,Function.comp_apply,ownUnionReceipt,finiteReceipt,enc]
    cases F : X z.1 i <;> cases G : X z.2 i <;> simp [om,F,G]
  have FC : (fun z : A×A=>(finiteReceipt H X z,((finiteReceipt H X z).1,pre z.1,pre z.2)))=f ∘ fn := rfl
  have E : invertPair ∘ nextPair om=(fun z : A×A=>(X z.1 i,X z.2 i)) := by
    funext z
    simp [invertPair,nextPair,om]
  rw [GC,FC,weighted_category_entropy_injective_label _ _ _ GI,
    weighted_category_entropy_injective_label _ _ _ FI,←E]
  simp_rw [categoryEntropy_invertPair]
  exact actual_finite_receipt_information_eq_entropy_drop w
    (fun z=>mul_nonneg (p0 _) (p0 _))
    (FranklV22YZExteriorActualMarkedMoments.om_pair_law_normalized p p1)
    co fn (physicalDown i) (physicalDown_exact H X pre i) d (nextPair om)

end FranklV22YZExteriorActualPhysicalOverflowBudget
#print axioms FranklV22YZExteriorActualPhysicalOverflowBudget.physical_original_source_nu
