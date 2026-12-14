import Suite.PPTActivationRepresentedConvex
import Suite.PPTActivationNoiseMix
namespace PPTActivationRepresented
open LeanSuite.PPTSlot
open PPTActivationSchmidt (convexNoiseMix finiteMaximallyMixed finite_maxmix_posDef)
open scoped Matrix Kronecker ComplexOrder BigOperators
noncomputable section
set_option maxHeartbeats 4400000
variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] [Nonempty A] [Nonempty B]

def LocalPPTPureImage (Z : Matrix (A×B) (A×B) ℂ) : Prop :=
  ∃ (D E : Type) (_ : Fintype D) (_ : Fintype E) (_ : DecidableEq D) (_ : DecidableEq E),
    ∃ (L : Matrix (D×A) (D×A) ℂ) (R : Matrix (E×B) (E×B) ℂ) (v : D×E→ℂ),
      PPTChoiPositive L ∧ PPTChoiPositive R ∧
      mapFromChoi (jointLocalChoi L R) (pairOuter v v)=Z

theorem local_PPT_pure_images_convex (X Y : Matrix (A×B) (A×B) ℂ)
    (x : LocalPPTPureImage X) (y : LocalPPTPureImage Y)
    (t : ℝ) (t0 : 0≤t) (t1 : t≤1) :
    LocalPPTPureImage (convexNoiseMix t X Y) := by
  obtain ⟨D,E,fD,fE,dD,dE,L,R,v,l,r,h⟩:=x
  obtain ⟨D',E',fD',fE',dD',dE',L',R',v',l',r',h'⟩:=y
  refine ⟨D⊕D',E⊕E',inferInstance,inferInstance,inferInstance,inferInstance,
    orthogonalInputFlags L L',orthogonalInputFlags R R',coherentFlaggedVector v v' t,
    flags_PPT _ _ l l', flags_PPT _ _ r r',?_⟩
  rw [orthogonal_flags_kill_coherent_cross_terms L L' R R' v v' t t0 t1,h,h']
  rfl

theorem represented_product_density
    (P : Matrix A A ℂ) (Q : Matrix B B ℂ) (p : P.PosSemidef) (q : Q.PosSemidef) :
    LocalPPTPureImage (P⊗ₖQ) := by
  let ea : (Unit×A)≃A := Equiv.uniqueProd A Unit
  let eb : (Unit×B)≃B := Equiv.uniqueProd B Unit
  let l := P.submatrix ea ea
  let r := Q.submatrix eb eb
  have lpt : (ptWord l).PosSemidef := by
    change (Pᵀ.submatrix ea ea).PosSemidef
    exact p.transpose.submatrix _
  have rpt : (ptWord r).PosSemidef := by
    change (Qᵀ.submatrix eb eb).PosSemidef
    exact q.transpose.submatrix _
  refine ⟨Unit,Unit,inferInstance,inferInstance,inferInstance,inferInstance,
    l,r,(fun _=>1),⟨p.submatrix _,lpt⟩,⟨q.submatrix _,rpt⟩,?_⟩
  ext ⟨i,k⟩ ⟨j,m⟩
  simp [mapFromChoi,jointLocalChoi,pairOuter,l,r,ea,eb]

theorem represented_maximally_mixed :
    LocalPPTPureImage (finiteMaximallyMixed (D:=A×B)) := by
  have e : finiteMaximallyMixed (D:=A×B)=
      (finiteMaximallyMixed (D:=A))⊗ₖ(finiteMaximallyMixed (D:=B)) := by
    rw [finiteMaximallyMixed,finiteMaximallyMixed,finiteMaximallyMixed,Matrix.smul_kronecker,
      Matrix.kronecker_smul,Matrix.one_kronecker_one,smul_smul]
    simp only [Fintype.card_prod,Nat.cast_mul,mul_inv_rev,Complex.ofReal_mul,mul_comm]
  rw [e]
  exact represented_product_density _ _ finite_maxmix_posDef.posSemidef finite_maxmix_posDef.posSemidef

theorem actual_seed_every_power_pure_image (n : ℕ) :
    LocalPPTPureImage (partyTensorPower (fun _ : Fin n=>PPTActivationSeed.normalizedSeed)) := by
  obtain ⟨L,R,l,r,eq⟩ := actual_seed_every_copy_has_local_PPT_representation n
  refine ⟨Fin n→PPTLinks.B,Fin n→PPTLinks.B,inferInstance,inferInstance,inferInstance,inferInstance,L,R,
    fun i=>if i.1=i.2 then 1 else 0,l,r,?_⟩
  rw [←eq,omegaProjector_rank_one]
  rfl

theorem actual_seed_every_power_noisy_pure_image (n : ℕ) (t : ℝ) (t0 : 0≤t) (t1 : t≤1) :
    LocalPPTPureImage (convexNoiseMix t (partyTensorPower (fun _ : Fin n=>PPTActivationSeed.normalizedSeed))
      finiteMaximallyMixed) :=
  local_PPT_pure_images_convex _ _ (actual_seed_every_power_pure_image n) represented_maximally_mixed t t0 t1

#print axioms actual_seed_every_power_noisy_pure_image
#print axioms local_PPT_pure_images_convex
end
end PPTActivationRepresented
