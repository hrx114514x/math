import Suite.PPTV23SeparableInteriorExpansion

namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators ComplexOrder Kronecker
noncomputable section
set_option maxHeartbeats 2000000
variable {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
local notation "K" => (A×B)
local notation "M" => Matrix K K ℂ

theorem separable_identity_entryMass_ball (X : M) (hx : X.IsHermitian) (b : entryMass X≤1/4) :
    productSeparable ((1:M)+X) := by
  let I := (K×K)×Bool×Bool
  let U (p : K×K) := Matrix.stdBasisMatrix p.1.1 p.2.1 (1:ℂ)
  let V (p : K×K) := Matrix.stdBasisMatrix p.1.2 p.2.2 (1:ℂ)
  let hA (k : I) := if k.2.1 then matrixHermImag (U k.1) else matrixHermReal (U k.1)
  let hB (k : I) := if k.2.2 then matrixHermImag (V k.1) else matrixHermReal (V k.1)
  let w (k : I) := if k.2.1 then
      (if k.2.2 then -(X k.1.1 k.1.2).re else -(X k.1.1 k.1.2).im)
    else (if k.2.2 then -(X k.1.1 k.1.2).im else (X k.1.1 k.1.2).re)
  have ah (k : I) : (hA k).IsHermitian := by
    unfold hA
    split
    · exact matrixHermImag_herm (U k.1)
    · exact matrixHermReal_herm (U k.1)
  have bh (k : I) : (hB k).IsHermitian := by
    unfold hB
    split
    · exact matrixHermImag_herm (V k.1)
    · exact matrixHermReal_herm (V k.1)
  have ba (k : I) : entryMass (hA k)≤1 := by
    have u : entryMass (U k.1)=1 := entryMass_matrixUnit k.1.1.1 k.1.2.1
    unfold hA
    split
    · exact (matrixHermImag_mass (U k.1)).trans_eq u
    · exact (matrixHermReal_mass (U k.1)).trans_eq u
  have bb (k : I) : entryMass (hB k)≤1 := by
    have v : entryMass (V k.1)=1 := entryMass_matrixUnit k.1.1.2 k.1.2.2
    unfold hB
    split
    · exact (matrixHermImag_mass (V k.1)).trans_eq v
    · exact (matrixHermReal_mass (V k.1)).trans_eq v
  have wb (k : I) : |w k|≤‖X k.1.1 k.1.2‖ := by
    unfold w
    split <;> split <;> try simp only [abs_neg]
    all_goals first | exact Complex.abs_re_le_norm _ | exact Complex.abs_im_le_norm _
  have we : (∑ k,|w k|)≤1 := by
    calc
      _ ≤ ∑ k : I,‖X k.1.1 k.1.2‖ := Finset.sum_le_sum (fun k _ => wb k)
      _ = 4*entryMass X := by simp [I,Fintype.sum_prod_type,entryMass,Fintype.sum_bool,Finset.mul_sum] <;> ring
      _ ≤ _ := by linarith
  have zz := signed_product_expansion_separable hA hB w ah bh ba bb we
  have id : (∑ k : I,(w k:ℂ)•(hA k⊗ₖhB k))=X := by
    calc
      _ = ∑ p : K×K,matrixHermReal ((X p.1 p.2)•(U p⊗ₖV p)) := by
        rw [Fintype.sum_prod_type]
        apply Finset.sum_congr rfl
        intro p _
        have e := matrixHermReal_cProd (X p.1 p.2) (U p) (V p)
        simp only [Fintype.sum_prod_type,Fintype.sum_bool,w,hA,hB,Bool.false_eq_true,if_true,if_false,Complex.real_smul,
          Complex.ofReal_neg]
        rw [e]
        ext x y
        simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,Complex.ofReal_neg]
        ring
      _ = X := by
        rw [← matrixHermReal_sum,← ordinary_units_expand_product X,matrixHermReal_of_herm X hx]
  rwa [id] at zz

theorem separable_scaled_identity_entryMass_ball (X : M) (a : ℝ) (a0 : 0<a)
    (hx : X.IsHermitian) (b : entryMass (X-(a:ℂ)•1)≤a/4) : productSeparable X := by
  let Y : M := ((a⁻¹:ℝ):ℂ)•(X-(a:ℂ)•1)
  have hh : Y.IsHermitian := by
    have H : (((a:ℂ)•(1:M)):M).IsHermitian :=
      (LeanSuite.GlueV10.real_smul_psd a a0.le Matrix.PosSemidef.one).isHermitian
    have h2 := hx.sub H
    unfold Y Matrix.IsHermitian
    rw [Matrix.conjTranspose_smul,(show (X-(a:ℂ)•1)ᴴ=X-(a:ℂ)•1 from h2)]
    simp
  have mass : entryMass Y≤1/4 := by
    unfold Y
    rw [entryMass_smul_exact,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr a0.le)]
    calc
      _ ≤ a⁻¹*(a/4) := mul_le_mul_of_nonneg_left b (inv_nonneg.mpr a0.le)
      _ = _ := by field_simp
  have r := productSeparable_nonneg_smul _ (separable_identity_entryMass_ball Y hh mass) a a0.le
  convert r using 1
  unfold Y
  rw [smul_add,smul_smul,← Complex.ofReal_mul,mul_inv_cancel₀ a0.ne',Complex.ofReal_one,one_smul]
  module

#print axioms separable_scaled_identity_entryMass_ball
end
end LeanSuite.PPTSlot
