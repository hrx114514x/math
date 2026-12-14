import Suite.PPTActivationForwardProjector
import Suite.PPTActivationForwardMaskTree
import Suite.PPTActivationForwardNormBridge
import Suite.PPTActivationUniformSubsetGap
import Suite.PPTV24QuantSourceArrays
namespace PPTActivationForward
open scoped Matrix Matrix.L2OpNorm ComplexOrder BigOperators InnerProductSpace
noncomputable section
variable {A B I : Type} [Fintype A] [DecidableEq A] [Fintype B] [Fintype I] [DecidableEq I] [Nonempty A]
set_option maxHeartbeats 1800000

def dotSpanningMask (a : I→A→ℂ) (S : Finset I) : Prop :=
  S.Nonempty ∧ ∀ x : A→ℂ,(∀ i∈S,star (a i) ⬝ᵥ x=0)→x=0

theorem bob_active_is_dot_spanning (a : I→A→ℂ) (b : I→B→ℂ)
    (un : ProductListUnextendible a b) {n : ℕ} (y : (Fin (n+1)→B)→ℂ) (yn : y≠0) :
    dotSpanningMask a (BobActive b y) := by
  let x : A→ℂ := fun _=>1
  have xn : x≠0 := by
    intro h
    have e := congrFun h (Classical.choice inferInstance)
    simp [x] at e
  obtain ⟨i,hi,_⟩ := bob_active_has_no_common_annihilator a b un y yn x xn
  exact ⟨⟨i,hi⟩,fun x hx=>by
    by_contra ne
    obtain ⟨j,hj,ne'⟩:=bob_active_has_no_common_annihilator a b un y yn x ne
    exact ne' (hx j hj)⟩

theorem mask_weighted_matrix_eq_subset (S : Finset I) (Q : I→Matrix A A ℂ) :
    (∑ i,(maskWeight S i:ℂ)•Q i)=
      (S.card:ℂ)⁻¹•∑ i∈S,Q i := by
  have e (i : I) : (maskWeight S i:ℂ)•Q i=
      if i∈S then (S.card:ℂ)⁻¹•Q i else 0 := by
    by_cases hi : i∈S <;> simp [maskWeight,hi]
  simp only [e,←Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter,Finset.smul_sum]

theorem actual_uniform_spanning_matrix_cap (a : I→A→ℂ)
    (an : ∀ i,LeanSuite.PPTSlot.quadSize (a i)=1) :
    ∃ c : ℝ,0≤c ∧ c<1 ∧ ∀ S,dotSpanningMask a S→
      ((c:ℂ)•(1:Matrix A A ℂ)-∑ i,(maskWeight S i:ℂ)•aliceForbidden (a i)).PosSemidef := by
  classical
  let φ := Matrix.toEuclideanCLM (n:=A) (𝕜:=ℂ)
  let Q := fun i=>aliceForbidden (a i)
  let P := fun i=>φ (Q i)
  have hq (i : I) := alice_forbidden_orthogonal (a i) (an i)
  have hP (i : I) : PPTActivationProjectionGap.IsProjection (P i) := by
    constructor
    · change star (φ (Q i))=φ (Q i)
      rw [←map_star]
      exact congrArg φ (hq i).1.eq
    · exact (map_mul φ (Q i) (Q i)).symm.trans (congrArg φ (hq i).2)
  obtain ⟨c,c0,c1,gap⟩:=PPTActivationProjectionGap.uniform_gap_all_spanning_projection_subsets P hP
  refine ⟨c,c0,c1,?_⟩
  intro S hS
  have good : PPTActivationProjectionGap.SpanningProjectionSubset P S := by
    refine ⟨hS.1,?_⟩
    intro x hx
    let vx : A→ℂ := (WithLp.equiv _ _) x
    have e (i : I) (hi : i∈S) : Q i*ᵥvx=vx := by
      have xx := congrArg (WithLp.equiv _ _) (hx i hi)
      simpa only [P,φ,Matrix.piLp_equiv_toEuclideanCLM,Matrix.toLin'_apply] using xx
    have zz := hS.2 vx (fun i hi=>(alice_forbidden_fixed_iff (a i) vx (an i)).1 (e i hi))
    apply (WithLp.equiv _ _).injective
    exact zz
  let M := ∑ i,(maskWeight S i:ℂ)•Q i
  have PSD (i : I) : (Q i).PosSemidef := by
    have hqi : PPTActivationEffects.OrthogonalProjection (Q i) := hq i
    simpa only [hqi.1.eq,hqi.2] using Matrix.posSemidef_conjTranspose_mul_self (Q i)
  have pM : M.PosSemidef := LeanSuite.PPTSlot.quant_source_psd_finite_sum _ _
    (fun i _=>PPTActivationEffects.nonneg_smul (PSD i) (mask_weight_nonneg _ _))
  apply (matrix_positive_operator_cap_iff M pM c c0).1
  have e : φ M=PPTActivationProjectionGap.UniformSubsetMean P S := by
    dsimp only [M]
    rw [mask_weighted_matrix_eq_subset]
    simp only [PPTActivationProjectionGap.UniformSubsetMean,map_smul,map_sum,P]
  rw [Matrix.cstar_norm_def]
  change ‖φ M‖≤c
  rw [e]
  exact gap S good

#print axioms bob_active_is_dot_spanning
#print axioms actual_uniform_spanning_matrix_cap
end
end PPTActivationForward
