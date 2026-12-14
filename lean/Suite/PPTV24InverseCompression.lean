import Suite.PPTV24ProbeTensorInvariants
namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators ComplexOrder
noncomputable section
variable {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

theorem inverse_compression_difference_isPSD (M : Matrix A A ℂ) (p : M.PosDef)
    (V : Matrix A B ℂ) (v : Vᴴ*V=1) :
    (Vᴴ*M⁻¹*V-(Vᴴ*M*V)⁻¹).PosSemidef := by
  let C := Vᴴ*M*V
  have inj : Function.Injective V.mulVec := by
    intro x y e
    have z := congrArg (Matrix.mulVec Vᴴ) e
    simp only [Matrix.mulVec_mulVec,v,Matrix.one_mulVec] at z
    exact z
  have c : C.PosDef := p.conjTranspose_mul_mul_same inj
  have mdet := isUnit_iff_ne_zero.mpr (probe_posDef_det_ne M p)
  have cdet := isUnit_iff_ne_zero.mpr (probe_posDef_det_ne C c)
  have mi : M*M⁻¹=1 := Matrix.mul_nonsing_inv M mdet
  have ci : C*C⁻¹=1 := Matrix.mul_nonsing_inv C cdet
  let Y := M⁻¹*V
  let Z := V*C⁻¹
  have my : M*Y=V := by dsimp [Y]; rw [←Matrix.mul_assoc,mi]; exact Matrix.one_mul _
  have ym : Yᴴ*M=Vᴴ := by
    have e := congrArg Matrix.conjTranspose my
    simpa [Matrix.conjTranspose_mul,p.isHermitian.eq] using e
  have yv : Yᴴ*V=Vᴴ*M⁻¹*V := by
    dsimp [Y]
    rw [Matrix.conjTranspose_mul,p.isHermitian.inv.eq]
  have zv : Zᴴ*V=C⁻¹ := by
    dsimp [Z]
    rw [Matrix.conjTranspose_mul,c.isHermitian.inv.eq,Matrix.mul_assoc,v,mul_one]
  have vz : Vᴴ*Z=C⁻¹ := by dsimp [Z]; rw [←Matrix.mul_assoc,v,one_mul]
  have zmz : Zᴴ*M*Z=C⁻¹ := by
    dsimp [Z]
    rw [Matrix.conjTranspose_mul,c.isHermitian.inv.eq]
    calc
      _ = C⁻¹*(C*C⁻¹) := by simp only [Matrix.mul_assoc,C]
      _ = _ := by rw [ci,mul_one]
  have zmy : Zᴴ*M*Y=C⁻¹ := by rw [Matrix.mul_assoc,my,zv]
  have h : (Y-Z)ᴴ*M*(Y-Z)=Vᴴ*M⁻¹*V-C⁻¹ := by
    rw [Matrix.conjTranspose_sub,Matrix.sub_mul,Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_sub,
      ym,vz,zmy,zmz]
    simp [Y,←Matrix.mul_assoc]
  change (Vᴴ*M⁻¹*V-C⁻¹).PosSemidef
  rw [←h]
  exact p.posSemidef.conjTranspose_mul_mul_same _

#print axioms inverse_compression_difference_isPSD
end
end LeanSuite.PPTSlot
