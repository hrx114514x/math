import Suite.PPTV24FlagBathChoi
import Suite.PPTV23PositiveOpen
import Suite.PPTV23MixSemigroupReset
import Suite.PPTV23PTTail
namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators ComplexOrder
noncomputable section
variable {A B : Type} [Fintype A] [DecidableEq A] [Nonempty A] [Fintype B] [DecidableEq B] [Nonempty B]
local notation "M" A => Matrix A A ℂ
local notation "L" A => (Matrix A A ℂ→ₗ[ℂ]Matrix A A ℂ)
local notation "C" A => Matrix (A×A) (A×A) ℂ
local notation "S" => A⊕B
local notation "J" => PPTChoi.choi

theorem flag_reset_PPT_small_cross (G : L A) (H : L B) (u : ℝ) (u0 : 0≤u) (u1 : u<1)
    (g : (ptWord (J G)).PosSemidef) (h : (ptWord (J H)).PosSemidef) :
    ∃ δ : ℝ,0<δ ∧ ∀ w : ℝ,0≤w → w<δ →
      (ptWord (J (mixDepolarize (flagBathMap G H w) u))).PosDef := by
  let P : C S := (u:ℂ)•(flagEmbedLeft (ptWord (J G))+flagEmbedRight (ptWord (J H)))
  let b := (1-u)/(Fintype.card S:ℝ)
  let X : C S := P+(b:ℂ)•1
  have b0 : 0<b := div_pos (sub_pos.mpr u1) (by exact_mod_cast (Fintype.card_pos : 0<Fintype.card S))
  have xp : X.PosDef := by
    have p : P.PosSemidef := LeanSuite.GlueV10.real_smul_psd _ u0
      ((flagEmbedLeft_psd (B:=B) _ g).add (flagEmbedRight_psd (A:=A) _ h))
    apply Matrix.PosDef.posSemidef_add p
    rw [Matrix.smul_one_eq_diagonal]
    exact Matrix.PosDef.diagonal (fun _ => Complex.pos_iff.mpr ⟨b0,by simp⟩)
  obtain ⟨e,ep,near⟩ := posDef_real_hermitian_stable X xp
  let Q : C S := ptWord (flagCrossChoi A B)
  let c := 1+u*entryMass Q
  have cn : 0≤u*entryMass Q := mul_nonneg u0 (entryMass_nonneg _)
  have c0 : 0<c := by dsimp [c]; linarith
  refine ⟨e/c,div_pos ep c0,?_⟩
  intro w w0 hw
  have eq : ptWord (J (mixDepolarize (flagBathMap G H w) u))=X+((u*w:ℝ):ℂ)•Q := by
    have hd : ptWord (J (depolarizeMap:L S))=J (depolarizeMap:L S) :=
      (depolarize_choi_rational_ppt : RationalPPTLink (J (depolarizeMap:L S))).2.1
    unfold mixDepolarize
    rw [choi_add_linear,choi_smul_linear,choi_smul_linear,flagBathMap_choi,ptWord_add,ptWord_smul,ptWord_add,
      ptWord_add,ptWord_smul,flagEmbedLeft_pt,flagEmbedRight_pt,ptWord_smul,
      hd,depolarizeMap_choi]
    unfold X P b Q
    simp only [div_eq_mul_inv,Complex.ofReal_mul,Complex.ofReal_sub,Complex.ofReal_one,Complex.ofReal_natCast,
      Complex.ofReal_inv,smul_smul,smul_add]
    abel
  rw [eq]
  apply near
  · apply xp.isHermitian.add
    have qh : Q.IsHermitian := wordHerm_preserved _ flagCrossChoi_herm
    unfold Matrix.IsHermitian
    rw [Matrix.conjTranspose_smul,qh.eq]
    simp
  · rw [add_sub_cancel_left,entryMass_real_smul,abs_of_nonneg (mul_nonneg u0 w0)]
    have hi := (lt_div_iff₀ c0).mp hw
    dsimp [c] at hi
    nlinarith

def flagLeftCorner (X : C S) : C A :=
  X.submatrix (fun i => (Sum.inl i.1,Sum.inl i.2)) (fun i => (Sum.inl i.1,Sum.inl i.2))

def flagRightCorner (X : C S) : C B :=
  X.submatrix (fun i => (Sum.inr i.1,Sum.inr i.2)) (fun i => (Sum.inr i.1,Sum.inr i.2))

theorem flagLeftCorner_sep (X : C S) (hX : productSeparable X) :
    productSeparable (flagLeftCorner X) := by
  rcases hX with ⟨n,a,b,w,hw,rfl⟩
  refine ⟨n,fun k i => a k (.inl i),fun k i => b k (.inl i),w,hw,?_⟩
  ext i j
  simp [flagLeftCorner,Matrix.sum_apply,Matrix.smul_apply,pairOuter,prodVec]

theorem flag_reset_left_exact (G : L A) (H : L B) (w u : ℝ) :
    flagLeftCorner (J (mixDepolarize (flagBathMap G H w) u))=
      (u:ℂ)•J G+(((1-u)/(Fintype.card S:ℝ):ℝ):ℂ)•1 := by
  unfold mixDepolarize
  rw [choi_add_linear,choi_smul_linear,choi_smul_linear,flagBathMap_choi,depolarizeMap_choi]
  ext i j
  simp [flagLeftCorner,flagEmbedLeft,flagEmbedRight,flagCrossChoi,pairOuter,flagDiagRight,
    Matrix.smul_apply,Matrix.one_apply,Complex.ofReal_div,div_eq_mul_inv,Prod.ext_iff]

theorem flag_reset_right_exact (G : L A) (H : L B) (w u : ℝ) :
    flagRightCorner (ptWord (J (mixDepolarize (flagBathMap G H w) u)))=
      ptWord ((u:ℂ)•J H+(((1-u)/(Fintype.card S:ℝ):ℝ):ℂ)•1) := by
  unfold mixDepolarize
  rw [choi_add_linear,choi_smul_linear,choi_smul_linear,flagBathMap_choi,depolarizeMap_choi]
  ext i j
  simp [flagRightCorner,ptWord,flagEmbedLeft,flagEmbedRight,flagCrossChoi,pairOuter,flagDiagLeft,
    Matrix.smul_apply,Matrix.one_apply,Complex.ofReal_div,div_eq_mul_inv,Prod.ext_iff]

#print axioms flag_reset_PPT_small_cross
#print axioms flag_reset_left_exact
#print axioms flag_reset_right_exact
end
end LeanSuite.PPTSlot
