import Suite.PPTV24FlagBathChoi
import Suite.PPTV24FlagBathTime
import Suite.PPTV24NoJumpCP
namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators ComplexOrder
noncomputable section
variable {A B : Type} [Fintype A] [DecidableEq A] [Nonempty A] [Fintype B] [DecidableEq B] [Nonempty B]
local notation "M" A => Matrix A A ℂ
local notation "L" A => (Matrix A A ℂ→ₗ[ℂ]Matrix A A ℂ)
local notation "C" A => Matrix (A×A) (A×A) ℂ
local notation "S" => A⊕B
local notation "J" => PPTChoi.choi

theorem flag_outer_psd {I : Type} [Fintype I] (x : I→ℂ) : (pairOuter x x).PosSemidef := by
  let E : Matrix I Unit ℂ := fun i _ => x i
  have e : E*Eᴴ=pairOuter x x := by ext i j; simp [E,Matrix.mul_apply,pairOuter]
  rw [←e]
  exact Matrix.posSemidef_self_mul_conjTranspose E

theorem flagEmbedLeft_id_choi :
    flagEmbedLeft (B:=B) (J (LinearMap.id : L A))=pairOuter flagDiagLeft flagDiagLeft := by
  ext ⟨i,j⟩ ⟨i',j'⟩
  cases i <;> cases j <;> cases i' <;> cases j' <;>
    simp [flagEmbedLeft,PPTChoi.choi,flagDiagLeft,pairOuter,Matrix.stdBasisMatrix,
      ite_mul,mul_ite,ite_and,apply_ite (star:ℂ→ℂ)]
  all_goals split_ifs <;> simp_all

theorem flagEmbedRight_id_choi :
    flagEmbedRight (A:=A) (J (LinearMap.id : L B))=pairOuter flagDiagRight flagDiagRight := by
  ext ⟨i,j⟩ ⟨i',j'⟩
  cases i <;> cases j <;> cases i' <;> cases j' <;>
    simp [flagEmbedRight,PPTChoi.choi,flagDiagRight,pairOuter,Matrix.stdBasisMatrix,
      ite_mul,mul_ite,ite_and,apply_ite (star:ℂ→ℂ)]
  all_goals split_ifs <;> simp_all

theorem flagEmbedLeft_sub (X Y : C A) (a : ℝ) :
    flagEmbedLeft (B:=B) (X-(a:ℂ)•Y)=flagEmbedLeft X-(a:ℂ)•flagEmbedLeft Y := by
  ext ⟨i,j⟩ ⟨i',j'⟩
  cases i <;> cases j <;> cases i' <;> cases j' <;> simp [flagEmbedLeft]
theorem flagEmbedRight_sub (X Y : C B) (a : ℝ) :
    flagEmbedRight (A:=A) (X-(a:ℂ)•Y)=flagEmbedRight X-(a:ℂ)•flagEmbedRight Y := by
  ext ⟨i,j⟩ ⟨i',j'⟩
  cases i <;> cases j <;> cases i' <;> cases j' <;> simp [flagEmbedRight]

theorem coherent_flag_term_PSD (a b w : ℝ) (w0 : 0≤w) (w1 : w≤1) :
    ((((a^2:ℝ):ℂ)•pairOuter (flagDiagLeft (A:=A) (B:=B)) flagDiagLeft+
      ((b^2:ℝ):ℂ)•pairOuter flagDiagRight flagDiagRight)+
      ((w*a*b:ℝ):ℂ)•flagCrossChoi A B).PosSemidef := by
  let x : S×S→ℂ := flagDiagLeft
  let y : S×S→ℂ := flagDiagRight
  let z := (a:ℂ)•x+(b:ℂ)•y
  have e : (((a^2:ℝ):ℂ)•pairOuter x x+((b^2:ℝ):ℂ)•pairOuter y y)+
      ((w*a*b:ℝ):ℂ)•flagCrossChoi A B =
      (w:ℂ)•pairOuter z z+(((1-w)*a^2:ℝ):ℂ)•pairOuter x x+(((1-w)*b^2:ℝ):ℂ)•pairOuter y y := by
    ext i j
    simp only [z,x,y,flagCrossChoi,pairOuter,Matrix.add_apply,Matrix.smul_apply,Pi.add_apply,Pi.smul_apply,
      smul_eq_mul,star_add,star_mul',Complex.star_def,Complex.conj_ofReal,Complex.ofReal_pow,
      Complex.ofReal_mul,Complex.ofReal_sub,Complex.ofReal_one]
    ring
  change (_:C S).PosSemidef
  rw [e]
  exact ((LeanSuite.GlueV10.real_smul_psd _ w0 (flag_outer_psd z)).add
    (LeanSuite.GlueV10.real_smul_psd _ (mul_nonneg (sub_nonneg.mpr w1) (sq_nonneg _)) (flag_outer_psd x))).add
      (LeanSuite.GlueV10.real_smul_psd _ (mul_nonneg (sub_nonneg.mpr w1) (sq_nonneg _)) (flag_outer_psd y))

theorem flagBathMap_CP_of_no_jump (G : L A) (H : L B) (a b w : ℝ) (w0 : 0≤w) (w1 : w≤1)
    (g : (J G-((a^2:ℝ):ℂ)•J (LinearMap.id:L A)).PosSemidef)
    (h : (J H-((b^2:ℝ):ℂ)•J (LinearMap.id:L B)).PosSemidef) :
    (J (flagBathMap G H (w*a*b:ℝ))).PosSemidef := by
  have p := flagEmbedLeft_psd (B:=B) _ g
  have q := flagEmbedRight_psd (A:=A) _ h
  have r := coherent_flag_term_PSD (A:=A) (B:=B) a b w w0 w1
  rw [flagEmbedLeft_sub,flagEmbedLeft_id_choi] at p
  rw [flagEmbedRight_sub,flagEmbedRight_id_choi] at q
  have e := (p.add q).add r
  rw [flagBathMap_choi]
  convert e using 1
  abel


theorem thresholdFlagSemigroup_CP (G : L A) (c δ t : ℝ) (c0 : 0<c) (d0 : 0≤δ) (t0 : 0≤t)
    (hp : (J (uniformizedMap G c)).PosSemidef) :
    (J (thresholdFlagSemigroup (B:=B) G c δ t)).PosSemidef := by
  let s := flagBathRate B
  have s0 : 0≤s := by
    dsimp [s,flagBathRate]
    exact add_nonneg (Real.log_nonneg (by linarith [show 0≤(Fintype.card B:ℝ) by positivity])) zero_le_one
  let a := Real.exp (-(c*t)/2)
  let b := Real.exp (-(s*t)/2)
  let w := Real.exp (-(δ*t))
  have w1 : w≤1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg d0 t0))
  have aeq : a^2=Real.exp (-(c*t)) := by dsimp [a]; rw [pow_two,←Real.exp_add]; congr 1; ring
  have beq : b^2=thresholdBathDamping (Fintype.card B) t := by
    dsimp [b,s,flagBathRate,thresholdBathDamping]
    rw [pow_two,←Real.exp_add]
    congr 1
    ring
  have hsc : ((w*a*b:ℝ):ℂ)=(Real.exp (-(((c+flagBathRate B)/2+δ)*t)):ℝ) := by
    dsimp [w,a,b,s]
    rw [←Real.exp_add,←Real.exp_add]
    congr 2
    ring
  unfold thresholdFlagSemigroup
  rw [←hsc]
  apply flagBathMap_CP_of_no_jump _ _ a b w (Real.exp_nonneg _) w1
  · rw [aeq]
    exact no_jump_choi_residual_CP G c t c0 t0 hp
  · rw [beq]
    unfold thresholdBathChannel
    rw [choi_add_linear,choi_smul_linear,choi_smul_linear,add_sub_cancel_left]
    apply LeanSuite.GlueV10.real_smul_psd
    · apply sub_nonneg.mpr
      exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg s0 t0))
    · exact depolarize_choi_rational_ppt.1

#print axioms thresholdFlagSemigroup_CP
#print axioms flagBathMap_CP_of_no_jump
end
end LeanSuite.PPTSlot
