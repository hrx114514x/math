import Suite.PPTV23ReversibleDiscreteCert
import Suite.PPTV23ReversibleExponentHS
import Suite.PPTV22BufferedPower

namespace LeanSuite.PPTSlot
open Filter
open scoped Matrix BigOperators ComplexOrder Topology
noncomputable section
set_option maxHeartbeats 1500000
variable {A : Type} [Fintype A] [DecidableEq A] [Nonempty A]
local notation "M" => Matrix A A ℂ
local notation "L" => M→ₗ[ℂ]M
local notation "C" => Matrix (A×A) (A×A) ℂ
local notation "D" => (depolarizeMap : L)
local notation "J" => PPTChoi.choi

def mixDepolarize (G : L) (t : ℝ) : L := (t:ℂ)•G+((1-t:ℝ):ℂ)•D

theorem mixDepolarize_power (G : L) (u : G 1=1) (v : ∀ X,(G X).trace=X.trace) (t : ℝ) (n : ℕ) :
    iterPositive (mixDepolarize G t) n = mixDepolarize (iterPositive G n) (t^(n+1)) := by
  unfold mixDepolarize
  rw [Complex.ofReal_sub,Complex.ofReal_one,depolarize_mix_powers G _ v u,
    Complex.ofReal_pow,Complex.ofReal_sub,Complex.ofReal_one]
  simp only [Complex.ofReal_pow]

theorem mixDepolarize_nonEB (G : L) (u : G 1=1) (v : ∀ X,(G X).trace=X.trace) (n : ℕ)
    (h : ¬productSeparable (J (iterPositive G n))) :
    ∃ t : ℝ,0<t ∧ t<1 ∧ ¬productSeparable (J (iterPositive (mixDepolarize G t) n)) := by
  let f (t : ℝ) : C := t^(n+1)•J (iterPositive G n)+(1-t^(n+1))•J D
  have hc : Continuous f := by unfold f; fun_prop
  have h0 : ∀ᶠ t : ℝ in 𝓝 1, ¬productSeparable (f t) := by
    change f ⁻¹' ({X:C | productSeparable X}ᶜ) ∈ 𝓝 1
    apply hc.continuousAt.preimage_mem_nhds
    apply productSeparable_closed.isOpen_compl.mem_nhds
    simpa [f] using h
  obtain ⟨ε,e0,eb⟩ := Metric.eventually_nhds_iff.mp h0
  let d : ℝ := min (1/2) (ε/2)
  have dp : 0<d := lt_min (by norm_num) (by positivity)
  have dhalf : d≤1/2 := min_le_left _ _
  have dε : d<ε := (min_le_right _ _).trans_lt (by linarith)
  have hd : dist (1-d) 1<ε := by rw [Real.dist_eq]; simpa [abs_of_pos dp] using dε
  refine ⟨1-d,by linarith,by linarith,?_⟩
  rw [mixDepolarize_power G u v]
  unfold mixDepolarize
  rw [choi_add_linear,choi_smul_linear,choi_smul_linear]
  exact eb hd

theorem mixDepolarize_balanced (G : L) (u : G 1=1) (v : ∀ X,(G X).trace=X.trace) (t : ℝ) :
    (mixDepolarize G t) 1=1 ∧ ∀ X,((mixDepolarize G t) X).trace=X.trace := by
  have d := depolarize_bistock_actual (A:=A)
  constructor
  · simp only [mixDepolarize,LinearMap.add_apply,LinearMap.smul_apply,u,d.1,←add_smul]
    simp
  · intro X
    simp only [mixDepolarize,LinearMap.add_apply,LinearMap.smul_apply,Matrix.trace_add,Matrix.trace_smul,v,d.2,←add_smul]
    simp

theorem mixDepolarize_selfadjoint (G : L) (g : HSSelfAdjoint G) (t : ℝ) :
    HSSelfAdjoint (mixDepolarize G t) := by
  apply superMatrix_hermitian_selfAdjoint
  have d := superMatrix_selfAdjoint_hermitian D (choi_hsSymmetric_selfAdjoint D hs_depolarizing_choi)
  have p := superMatrix_selfAdjoint_hermitian G g
  simp only [mixDepolarize,map_add,map_smul]
  apply Matrix.IsHermitian.add
  · unfold Matrix.IsHermitian
    rw [Matrix.conjTranspose_smul,(show (superMatrix G)ᴴ=superMatrix G from p)]
    simp
  · unfold Matrix.IsHermitian
    rw [Matrix.conjTranspose_smul,(show (superMatrix D)ᴴ=superMatrix D from d)]
    simp

theorem mixDepolarize_pt (G : L) (w : ptWord (J G)=J G) (l : ptLabel (J G)=J G) (t : ℝ) :
    ptWord (J (mixDepolarize G t))=J (mixDepolarize G t) ∧
    ptLabel (J (mixDepolarize G t))=J (mixDepolarize G t) := by
  unfold mixDepolarize
  simp only [choi_add_linear,choi_smul_linear,ptWord_add,ptWord_smul,w,depolarize_choi_rational_ppt.2.1,true_and]
  simp only [ptLabel_add_explicit]
  change (t:ℂ)•ptLabel (J G)+((1-t:ℝ):ℂ)•ptLabel (J D)=_
  rw [l,depolarize_choi_rational_ppt.2.2.1]

theorem square_superMatrix_positive (G : L) (g : HSSelfAdjoint G) :
    (superMatrix (G.comp G)).PosSemidef := by
  have h := Matrix.posSemidef_conjTranspose_mul_self (superMatrix G)
  rw [(show (superMatrix G)ᴴ=superMatrix G from superMatrix_selfAdjoint_hermitian G g)] at h
  rw [show G.comp G=G*G from rfl,map_mul]
  exact h

theorem square_hs (G : L) (g : HSSelfAdjoint G) : HSSelfAdjoint (G.comp G) :=
  superMatrix_hermitian_selfAdjoint _ (square_superMatrix_positive G g).isHermitian

#print axioms mixDepolarize_nonEB
#print axioms square_superMatrix_positive
end
end LeanSuite.PPTSlot
