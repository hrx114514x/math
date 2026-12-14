import Suite.PPTV23HSAdjoint
import Suite.PPTV23PositiveOpen
import Suite.PPTV22PaddedCertificate

namespace LeanSuite.PPTSlot
open Filter
open scoped Matrix BigOperators ComplexOrder Topology
noncomputable section
variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
local notation "C" => Matrix (A×B) (A×B) ℂ

theorem real_dualPT_Hermitian (Y : C) (hr : ∀ i j,star (Y i j)=Y i j)
    (w : ptWord Y=Y) (l : ptLabel Y=Y) : Y.IsHermitian := by
  ext p q
  change star (Y q p)=Y p q
  rw [hr]
  rcases p with ⟨a,b⟩
  rcases q with ⟨c,d⟩
  have x := congrFun (congrFun w (c,d)) (a,b)
  have y := congrFun (congrFun l (a,b)) (c,d)
  exact x.symm.trans y

/-- Every neighborhood of a real PSD both-PT-invariant link
contains a rational PSD link with both symmetries, and strictly
positive whenever the local parties are nonempty. -/
theorem rationalize_real_PPT_link_in_neighborhood [Nonempty A] [Nonempty B]
    (X : C) (p : X.PosSemidef) (w : ptWord X=X) (l : ptLabel X=X)
    (real : ∀ i j,X i j=((X i j).re:ℂ))
    (U : Set C) (op : IsOpen U) (inU : X∈U) :
    ∃ Y∈U,Y.PosDef ∧ RationalPPTLink Y := by
  have T : Continuous (fun r : ℝ => X+r•(1:C)) := continuous_const.add (continuous_id.smul continuous_const)
  have he : ∀ᶠ t : ℝ in 𝓝 0, X+t•(1:C)∈U := by
    change (fun t : ℝ => X+t•(1:C)) ⁻¹' U∈𝓝 0
    exact T.continuousAt (op.mem_nhds (by simpa using inU))
  obtain ⟨r,hp,hr⟩ := Metric.eventually_nhds_iff.mp he
  let a := r/2
  have a0 : 0<a := half_pos hp
  let Z := X+a•(1:C)
  have zU : Z∈U := hr (by rw [Real.dist_eq,sub_zero,abs_of_nonneg a0.le]; dsimp [a]; linarith)
  have zp : Z.PosDef := by
    apply Matrix.PosDef.posSemidef_add p
    change ((a:ℂ)•(1:C)).PosDef
    rw [Matrix.smul_one_eq_diagonal]
    apply Matrix.posDef_diagonal_iff.mpr
    intro i
    exact Complex.pos_iff.mpr ⟨(Complex.ofReal_re a).symm ▸ a0,Complex.ofReal_im a⟩
  have zw : ptWord Z=Z := by
    change ptWord (X+(a:ℂ)•(1:C))=_
    rw [ptWord_add,ptWord_smul,w,ptWord_one]
    rfl
  have zl : ptLabel Z=Z := by
    change ptLabel (X+(a:ℂ)•(1:C))=_
    have e : ptLabel (X+(a:ℂ)•(1:C))=ptLabel X+(a:ℂ)•ptLabel (1:C) := rfl
    rw [e,l,ptLabel_one]
    rfl
  have zr (i j) : Z i j=((Z i j).re:ℂ) := by
    by_cases h : i=j
    · simp only [Z,Matrix.add_apply,Matrix.smul_apply,Complex.real_smul,Matrix.one_apply,h,if_true,
        mul_one,Complex.add_re,Complex.ofReal_re,Complex.ofReal_add]
      exact congrArg (fun z : ℂ => z+(a:ℂ)) (real j j)
    · simpa [Z,Matrix.one_apply,h,Complex.real_smul] using real i j
  obtain ⟨c,c0,H⟩ := posDef_real_hermitian_stable Z zp
  let V : Set C := U ∩ {Y | entryMass (Y-Z)<c}
  have cv : Continuous (fun Y : C => entryMass (Y-Z)) := by unfold entryMass; fun_prop
  have vOp : IsOpen V := op.inter (isOpen_lt cv continuous_const)
  have vZ : Z∈V := by
    refine ⟨zU,?_⟩
    change entryMass (Z-Z)<c
    simpa [entryMass] using c0
  obtain ⟨Y,YV,yr,yw,yl⟩ := real_partial_transpose_rational_dense Z zr zw zl V vOp vZ
  have pd := H Y (real_dualPT_Hermitian Y (fun i j => rational_real_scalar (yr i j)) yw yl) YV.2
  exact ⟨Y,YV.1,pd,pd.posSemidef,yw,yl,yr⟩

#print axioms rationalize_real_PPT_link_in_neighborhood
end
end LeanSuite.PPTSlot
