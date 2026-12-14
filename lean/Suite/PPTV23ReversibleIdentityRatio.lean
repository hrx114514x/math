import Suite.PPTV23ReversibleTagPPT

namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators ComplexOrder
noncomputable section
variable {A : Type} [Fintype A] [DecidableEq A] [Nonempty A]
local notation "M" => Matrix A A ℂ
local notation "C" => Matrix (A×A) (A×A) ℂ
local notation "L" => M→ₗ[ℂ]M
local notation "D" => (depolarizeMap : L)
local notation "J" => PPTChoi.choi

def literalSwapOp : C := fun p q => if p=q.swap then 1 else 0

theorem ptWord_choi_identity_swap : ptWord (J (LinearMap.id:L))=literalSwapOp := by
  ext p q
  rcases p with ⟨a,b⟩
  rcases q with ⟨c,d⟩
  simp [ptWord,PPTChoi.choi,Matrix.stdBasisMatrix,literalSwapOp,eq_comm,and_comm]

theorem literalSwapOp_herm : (literalSwapOp (A:=A)).IsHermitian := by
  ext p q
  simp only [Matrix.conjTranspose_apply,literalSwapOp]
  have equ : q=p.swap ↔ p=q.swap := by
    constructor <;> intro h <;> rw [h,Prod.swap_swap]
  simp [equ,apply_ite (star:ℂ→ℂ)]

theorem literalSwapOp_sq : literalSwapOp (A:=A)*literalSwapOp=(1:C) := by
  ext p q
  simp only [Matrix.mul_apply,literalSwapOp]
  rw [Finset.sum_eq_single p.swap]
  · simp [Matrix.one_apply]
  · intro i _ ne
    have z : p≠i.swap := fun e => ne (by rw [e,Prod.swap_swap])
    simp [z]
  · simp

theorem literalSwapOp_add_one_psd : ((1:C)+literalSwapOp).PosSemidef := by
  have e : ((1:C)+literalSwapOp)ᴴ*((1:C)+literalSwapOp)=
      (2:ℂ)•((1:C)+literalSwapOp) := by
    rw [Matrix.conjTranspose_add,Matrix.conjTranspose_one,(show literalSwapOpᴴ=literalSwapOp from literalSwapOp_herm)]
    simp only [add_mul,mul_add,one_mul,mul_one,literalSwapOp_sq]
    module
  have p := Matrix.posSemidef_conjTranspose_mul_self ((1:C)+literalSwapOp)
  rw [e] at p
  have z := LeanSuite.GlueV10.real_smul_psd (1/2) (by norm_num) p
  rwa [smul_smul,show (((1/2:ℝ):ℂ)*(2:ℂ))=1 by norm_num,one_smul] at z

theorem strictPPT_identity_ratio (a b : ℝ) (a0 : 0≤a) (ratio : (Fintype.card A:ℝ)*a<b) :
    (ptWord (((a:ℂ)•J (LinearMap.id:L))+(b:ℂ)•J D)).PosDef := by
  have d : ptWord (J D)=J D := depolarize_choi_rational_ppt.2.1
  rw [ptWord_add,ptWord_smul,ptWord_smul,ptWord_choi_identity_swap,d,depolarizeMap_choi,smul_smul]
  let c : ℝ := b/(Fintype.card A:ℝ)-a
  have cp : 0<c := by
    have p : 0<(Fintype.card A:ℝ) := by positivity
    exact sub_pos.mpr ((lt_div_iff₀ p).mpr (by simpa [mul_comm] using ratio))
  have e : (a:ℂ)•literalSwapOp+((b:ℂ)*(Fintype.card A:ℂ)⁻¹)•(1:C) =
      (a:ℂ)•((1:C)+literalSwapOp)+(c:ℂ)•(1:C) := by
    dsimp [c]
    push_cast
    rw [div_eq_mul_inv]
    ext x y
    simp only [Matrix.smul_apply,Matrix.add_apply,Complex.real_smul,smul_eq_mul,Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_inv,Complex.ofReal_natCast]
    ring
  rw [e]
  apply Matrix.PosDef.posSemidef_add (LeanSuite.GlueV10.real_smul_psd a a0 literalSwapOp_add_one_psd)
  rw [Matrix.smul_one_eq_diagonal]
  exact Matrix.PosDef.diagonal (fun _ => Complex.pos_iff.mpr ⟨cp,by simp⟩)

#print axioms strictPPT_identity_ratio
end
end LeanSuite.PPTSlot
