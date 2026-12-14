import Suite.PPTV23PTTail

namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators Matrix.L2OpNorm ComplexOrder
noncomputable section
variable {A : Type} [Fintype A] [DecidableEq A] [Nonempty A]
local notation "M" => Matrix A A ℂ
local notation "E" => M→ₗ[ℂ]M
local notation "C" => Matrix (A×A) (A×A) ℂ
local notation "J" => PPTChoi.choi
local notation "d" => (Fintype.card A:ℝ)

theorem poisson_late_pt_noise_margin (F : E) (lam g : ℝ) (lam0 : 0≤lam) (cut : ℕ)
    (cp : (J F).PosSemidef) (tp : ∀ X,(F X).trace=X.trace)
    (late : ∀ (i : ℕ), cut ≤ i → (ptWord (J (mapPower0 F i))).PosSemidef)
    (margin : 0<(1-Real.exp (-g))/d-Real.exp (-g)*d^5*poissonLowerMass lam cut) :
    let X := J (resetMap F depolarizeMap lam g 1)
    (ptWord X).PosDef := by
  dsimp only
  let s := Real.exp (-g)
  let bad := ∑ i∈Finset.range cut,poissonWeight lam i•ptWord (J (mapPower0 F i))
  let p := poissonLowerMass lam cut
  let good := ptWord (J (poissonMap F lam))-bad
  have gt : good.PosSemidef :=
    psd_hasSum_actual _ _ (ppt_tail_decompose F lam cut) (fun i =>
      LeanSuite.GlueV10.real_smul_psd _ (poissonWeight_nonneg _ lam0 _)
        (late (i+cut) (Nat.le_add_left _ _)))
  have bt : ((d^5*p:ℝ)•(1:C)+bad).PosSemidef := by
    have tpPow (i : ℕ) : ∀ X,(mapPower0 F i X).trace=X.trace := by
      induction i with
      | zero => simp [mapPower0]
      | succ n ih => simp [mapPower0,LinearMap.comp_apply,tp,ih]
    let U (i : ℕ) : C := poissonWeight lam i • ((d^5:ℝ)•(1:C)+ptWord (J (mapPower0 F i)))
    have u : (∑ i∈Finset.range cut,U i).PosSemidef := by
      apply psd_finite_sum_actual
      intro i _
      exact LeanSuite.GlueV10.real_smul_psd _ (poissonWeight_nonneg _ lam0 i)
        (pt_lower_uniform (mapPower0 F i) (mapPower0_choi_psd F cp i) (tpPow i))
    have eq : (∑ i∈Finset.range cut,U i)=(d^5*p:ℝ)•(1:C)+bad := by
      dsimp [U,bad,p,poissonLowerMass,poissonWeight]
      simp only [smul_add,smul_smul,Finset.sum_add_distrib,← Finset.sum_smul,mul_comm _ (d^5),← Finset.mul_sum]
    rwa [eq] at u
  have base : (s•((d^5*p:ℝ)•(1:C)+bad)+s•good).PosSemidef :=
    (LeanSuite.GlueV10.real_smul_psd _ (Real.exp_nonneg _) bt).add
      (LeanSuite.GlueV10.real_smul_psd _ (Real.exp_nonneg _) gt)
  let delta := (1-s)/d-s*d^5*p
  have dd : ((delta:ℝ)•(1:C)).PosDef := by
    change ((delta:ℂ)•(1:C)).PosDef
    rw [Matrix.smul_one_eq_diagonal]
    apply Matrix.posDef_diagonal_iff.mpr
    intro i
    exact Complex.pos_iff.mpr ⟨(Complex.ofReal_re delta).symm ▸ margin,Complex.ofReal_im delta⟩
  have co : ptWord (J (resetMap F depolarizeMap lam g 1)) =
      ((s•((d^5*p:ℝ)•(1:C)+bad)+s•good)+delta•(1:C)) := by
    rw [resetMap_decomposition,mul_one,mul_one]
    change ptWord (J ((s:ℂ)•poissonMap F lam+((1-s:ℝ):ℂ)•depolarizeMap))=_
    rw [choi_add_linear,choi_smul_linear,choi_smul_linear,depolarizeMap_choi]
    have c : ptWord ((s:ℂ)•J (poissonMap F lam)+((1-s:ℝ):ℂ)•((Fintype.card A:ℂ)⁻¹•(1:C)))=
      (s:ℂ)•ptWord (J (poissonMap F lam))+((1-s:ℝ):ℂ)•ptWord ((Fintype.card A:ℂ)⁻¹•(1:C)) := rfl
    rw [c,ptWord_smul,ptWord_one,smul_smul]
    dsimp [good,delta]
    ext i j
    simp only [Matrix.add_apply,Matrix.smul_apply,Matrix.sub_apply,Complex.real_smul,smul_eq_mul,
      Complex.ofReal_sub,Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_one,
      Complex.ofReal_natCast,Complex.ofReal_inv,div_eq_mul_inv]
    ring
  rw [co]
  exact Matrix.PosDef.posSemidef_add base dd

#print axioms poisson_late_pt_noise_margin
end
end LeanSuite.PPTSlot
