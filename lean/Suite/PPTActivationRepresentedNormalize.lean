import Suite.PPTActivationRepresentedNoise
import Suite.PPTActivationConverseNormalized
namespace PPTActivationRepresented
open LeanSuite.PPTSlot
open PPTActivationFiniteGame (unitColumn unitColumn_norm)
open scoped Matrix ComplexOrder BigOperators
noncomputable section
set_option maxHeartbeats 3600000
variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

def LocalPPTUnitPureImage (Z : Matrix (A×B) (A×B) ℂ) : Prop :=
  ∃ (D E : Type) (_ : Fintype D) (_ : Fintype E) (_ : DecidableEq D) (_ : DecidableEq E),
    ∃ (L : Matrix (D×A) (D×A) ℂ) (R : Matrix (E×B) (E×B) ℂ) (v : D×E→ℂ),
      PPTChoiPositive L ∧ PPTChoiPositive R ∧ quadSize v=1 ∧
      mapFromChoi (jointLocalChoi L R) (pairOuter v v)=Z

theorem local_PPT_pure_image_can_normalize (Z : Matrix (A×B) (A×B) ℂ)
    (h : LocalPPTPureImage Z) (tr : Z.trace=1) :
    LocalPPTUnitPureImage Z := by
  obtain ⟨D,E,dF,eF,dD,eD,L,R,v,l,r,eq⟩ := h
  have v0 : v≠0 := by
    intro e
    have z : pairOuter v v=0 := by ext; simp [pairOuter,e]
    have bad : Z=0 := by rw [←eq,z,map_zero]
    rw [bad,Matrix.trace_zero] at tr
    exact zero_ne_one tr
  let q : ℝ := quadSize v
  have q0 : 0<q := quadSize_pos_of_ne_zero v v0
  let L' := (q:ℂ)•L
  let v' := unitColumn v
  have lp : PPTChoiPositive L' :=
    ⟨PPTActivationEffects.nonneg_smul l.1 q0.le,PPTActivationEffects.nonneg_smul l.2 q0.le⟩
  have eu : v'=( ((Real.sqrt q)⁻¹:ℝ):ℂ)•v := rfl
  have ss : ((Real.sqrt q)⁻¹:ℝ)^2=q⁻¹ := by rw [inv_pow,Real.sq_sqrt q0.le]
  have pp : pairOuter v' v'=((q⁻¹:ℝ):ℂ)•pairOuter v v := by
    rw [eu]
    ext i j
    let c : ℝ := (Real.sqrt q)⁻¹
    change ((c:ℂ)*v i)*star ((c:ℂ)*v j)=(q⁻¹:ℝ)*(v i*star (v j))
    rw [←ss,pow_two,Complex.ofReal_mul,star_mul',show star (c:ℂ)=(c:ℂ) from Complex.conj_ofReal _]
    dsimp only [c]
    ring
  have ll : jointLocalChoi L' R=(q:ℂ)•jointLocalChoi L R := by
    ext i j
    simp [L',jointLocalChoi,smul_eq_mul,mul_assoc]
  have mm : mapFromChoi ((q:ℂ)•jointLocalChoi L R) (pairOuter v v)=
      (q:ℂ)•mapFromChoi (jointLocalChoi L R) (pairOuter v v) := by
    ext i j
    simp only [mapFromChoi,LinearMap.coe_mk,AddHom.coe_mk,Matrix.of_apply,
      Matrix.smul_apply,smul_eq_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    ring
  refine ⟨D,E,dF,eF,dD,eD,L',R,v',lp,r,unitColumn_norm _ v0,?_⟩
  rw [pp,map_smul,ll,mm,smul_smul,←Complex.ofReal_mul,inv_mul_cancel₀ q0.ne',Complex.ofReal_one,one_smul,eq]

/-- A separate protocol theorem can derive its own zero-key predicate.
This lemma only checks and supplies the actual normalized pure input. -/
theorem transfer_to_external_zero_key_theorem
    (ZeroKey : Matrix (A×B) (A×B) ℂ→Prop)
    (external : ∀ Z : Matrix (A×B) (A×B) ℂ,Z.trace=1→LocalPPTUnitPureImage Z→ZeroKey Z)
    (Z : Matrix (A×B) (A×B) ℂ) (tr : Z.trace=1) (r : LocalPPTPureImage Z) :
    ZeroKey Z :=
  external Z tr (local_PPT_pure_image_can_normalize Z r tr)

#print axioms local_PPT_pure_image_can_normalize
end
end PPTActivationRepresented
