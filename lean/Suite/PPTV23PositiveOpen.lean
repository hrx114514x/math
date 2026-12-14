import Suite.PPTV15SupportedTrace
import Suite.PPTV23RationalPTDensity

namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators ComplexOrder
noncomputable section
variable {A : Type} [Fintype A] [DecidableEq A] [Nonempty A]
local notation "M" => Matrix A A ℂ

theorem posDef_margin_exists (X : M) (p : X.PosDef) :
    ∃ c : ℝ, 0<c ∧ (X-(c:ℂ)•(1:M)).PosSemidef := by
  have h := p.isHermitian
  obtain ⟨i,_,min⟩ := Finset.exists_min_image Finset.univ h.eigenvalues Finset.univ_nonempty
  let c := h.eigenvalues i/2
  have cp : 0<c := by
    have e := p.eigenvalues_pos i
    dsimp [c]
    linarith
  let U : M := h.eigenvectorUnitary
  have e : U*Uᴴ=1 := Matrix.mem_unitaryGroup_iff.mp h.eigenvectorUnitary.property
  let d := Matrix.diagonal (fun j => (h.eigenvalues j:ℂ)-(c:ℂ))
  have d0 : d.PosSemidef := by
    apply Matrix.posSemidef_diagonal_iff.mpr
    intro j
    exact Complex.nonneg_iff.mpr ⟨by
      simp only [Complex.sub_re,Complex.ofReal_re]
      have cc := min j (Finset.mem_univ j)
      dsimp [c]
      linarith [p.eigenvalues_pos i],by simp⟩
  have dd : d=Matrix.diagonal (Complex.ofReal∘h.eigenvalues)-(c:ℂ)•(1:M) := by
    ext a b
    by_cases zz : a=b <;> simp [d,zz,Matrix.one_apply,Matrix.diagonal_apply]
  have eq : U*d*Uᴴ=X-(c:ℂ)•(1:M) := by
    rw [dd,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,e]
    congr 1
    exact h.spectral_theorem.symm
  exact ⟨c,cp,eq ▸ d0.mul_mul_conjTranspose_same U⟩

theorem posDef_real_hermitian_stable (X : M) (p : X.PosDef) :
    ∃ c : ℝ, 0<c ∧ ∀ Y : M,Y.IsHermitian → entryMass (Y-X)<c → Y.PosDef := by
  obtain ⟨c,c0,hc⟩ := posDef_margin_exists X p
  refine ⟨c,c0,fun Y yh he => ?_⟩
  let e := entryMass (Y-X)
  have e0 : 0≤e := entryMass_nonneg _
  have hm : entryMass (X-Y)≤e := by
    have eqq : X-Y=-(Y-X) := by abel
    rw [eqq]
    dsimp [e,entryMass]
    simp only [Matrix.neg_apply,norm_neg]
    rfl
  have po := real_smul_proj_dominates (1:M) (X-Y) Matrix.isHermitian_one (by simp)
    (p.isHermitian.sub yh) (by simp) e hm
  have P : (X-(c:ℂ)•(1:M)+((e:ℂ)•(1:M)-(X-Y))).PosSemidef := hc.add po
  have D : ((((c-e:ℝ):ℂ)•(1:M))).PosDef := by
    rw [Matrix.smul_one_eq_diagonal]
    apply Matrix.posDef_diagonal_iff.mpr
    intro i
    exact Complex.pos_iff.mpr ⟨(Complex.ofReal_re (c-e)).symm ▸ sub_pos.mpr he,Complex.ofReal_im (c-e)⟩
  have Q := Matrix.PosDef.posSemidef_add P D
  have eq : X-(c:ℂ)•(1:M)+((e:ℂ)•(1:M)-(X-Y))+((c-e:ℝ):ℂ)•(1:M)=Y := by
    rw [Complex.ofReal_sub,sub_smul]
    abel
  rwa [eq] at Q

#print axioms posDef_margin_exists
#print axioms posDef_real_hermitian_stable
end
end LeanSuite.PPTSlot
