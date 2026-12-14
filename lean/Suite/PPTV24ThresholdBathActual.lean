import Suite.PPTV24ThresholdBathScalar
import Suite.PPTV23ReversibleIdentityRatio
namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators ComplexOrder
open LeanSuite.GlueV10 (form)
noncomputable section
variable {A : Type} [Fintype A] [DecidableEq A] [Nonempty A]
local notation "C" => Matrix (A×A) (A×A) ℂ
local notation "M" => Matrix A A ℂ
local notation "J" => PPTChoi.choi

def thresholdBathChannel (t : ℝ) : M →ₗ[ℂ] M :=
  let w := thresholdBathDamping (Fintype.card A) t
  (w:ℂ)•LinearMap.id+((1-w:ℝ):ℂ)•depolarizeMap

theorem thresholdBath_PPT_one :
    (ptWord (J (thresholdBathChannel (A:=A) 1))).PosDef := by
  let l : ℝ := Fintype.card A
  have l0 : 0<l := by dsimp [l]; exact_mod_cast (Fintype.card_pos : 0<Fintype.card A)
  let w := thresholdBathDamping l 1
  have h := threshold_bath_time_one_weight l l0
  have k : (l+1)*w<1 := by
    have lm : 0<l+1 := by linarith
    exact (mul_comm _ _).le.trans_lt ((lt_div_iff₀ lm).mp (by simpa [one_div] using h))
  unfold thresholdBathChannel
  rw [choi_add_linear,choi_smul_linear,choi_smul_linear]
  apply strictPPT_identity_ratio w (1-w) (Real.exp_nonneg _)
  change l*w<1-w
  nlinarith

theorem literalSwapOp_apply_vec (u : A×A→ℂ) (p : A×A) :
    (literalSwapOp*ᵥu) p=u p.swap := by
  simp only [Matrix.mulVec,dotProduct,literalSwapOp]
  rw [Finset.sum_eq_single p.swap]
  · simp
  · intro q _ hq
    have ne : p≠q.swap := by intro e; apply hq; rw [e,Prod.swap_swap]
    simp [ne]
  · simp

def bathAntiVec (i j : A) : A×A→ℂ :=
  fun p => (if p=(i,j) then 1 else 0)-(if p=(j,i) then 1 else 0)

theorem bathAntiVec_swap (i j : A) (p : A×A) :
    bathAntiVec i j p.swap= -bathAntiVec i j p := by
  have h₁ : p.swap=(i,j) ↔ p=(j,i) := by cases p; simp [eq_comm,and_comm]
  have h₂ : p.swap=(j,i) ↔ p=(i,j) := by cases p; simp [eq_comm,and_comm]
  simp [bathAntiVec,h₁,h₂]

theorem bathAntisymmetric_eigenvalue (i j : A) (a b : ℝ) :
    ((((a:ℂ)•literalSwapOp+(b:ℂ)•(1:C))*ᵥbathAntiVec i j)) =
      ((b-a:ℝ):ℂ)•bathAntiVec i j := by
  ext p
  simp only [Matrix.add_mulVec,Matrix.smul_mulVec_assoc,Matrix.one_mulVec,Pi.add_apply,Pi.smul_apply,
    smul_eq_mul,literalSwapOp_apply_vec,bathAntiVec_swap,Complex.ofReal_sub]
  ring

theorem bathAntisymmetric_notPSD (i j : A) (ne : i≠j) (a b : ℝ) (h : b-a<0) :
    ¬((a:ℂ)•literalSwapOp+(b:ℂ)•(1:C)).PosSemidef := by
  intro p
  let v := bathAntiVec i j
  have v0 : v≠0 := by
    intro e
    have k := congrFun e (i,j)
    simp [v,bathAntiVec,ne,Ne.symm ne] at k
  have s : 0<quadSize v := quadSize_pos_of_ne_zero v v0
  have E := p.2 v
  rw [bathAntisymmetric_eigenvalue i j a b] at E
  rw [dotProduct_smul,show star v ⬝ᵥ v=(quadSize v:ℂ) by simpa [form] using form_one_real v] at E
  have z := (Complex.le_def.mp E).1
  simp only [Complex.zero_re,smul_eq_mul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at z
  exact (not_le_of_gt (mul_neg_of_neg_of_pos h s)) z


def thresholdBathResetCorner (γ b t : ℝ) : C :=
  let u := Real.exp (-γ*t)
  (u:ℂ)•J (thresholdBathChannel t)+(((1-u)/(b+Fintype.card A):ℝ):ℂ)•1

theorem thresholdBathResetCorner_pt (γ b t : ℝ) :
    ptWord (thresholdBathResetCorner (A:=A) γ b t)=
      (((Real.exp (-γ*t)*thresholdBathDamping (Fintype.card A) t:ℝ):ℂ)•literalSwapOp)+
      (((Real.exp (-γ*t)*((1-thresholdBathDamping (Fintype.card A) t)/Fintype.card A)+
       (1-Real.exp (-γ*t))/(b+Fintype.card A):ℝ):ℂ)•1) := by
  unfold thresholdBathResetCorner thresholdBathChannel
  rw [choi_add_linear,choi_smul_linear,choi_smul_linear,ptWord_add,ptWord_smul,ptWord_add,
    ptWord_smul,ptWord_smul,ptWord_choi_identity_swap,ptWord_smul,ptWord_one]
  have d : ptWord (J (depolarizeMap:M→ₗ[ℂ]M))=J (depolarizeMap:M→ₗ[ℂ]M) :=
    depolarize_choi_rational_ppt.2.1
  rw [d,depolarizeMap_choi]
  ext i j
  simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,Complex.ofReal_mul,Complex.ofReal_div,
    Complex.ofReal_inv,Complex.ofReal_natCast,Complex.ofReal_add]
  rw [div_eq_mul_inv]
  ring

theorem thresholdBath_actual_half_NPT (γ b : ℝ) (γ0 : 0≤γ) (b0 : 0≤b) :
    ∃ L : ℕ, ∀ l : ℕ, L≤l → ∀ (A : Type) [Fintype A] [DecidableEq A] [Nonempty A],
      Fintype.card A=l →
      ¬(ptWord (thresholdBathResetCorner (A:=A) γ b (1/2))).PosSemidef := by
  obtain ⟨L,hL⟩ := threshold_bath_half_negative γ b γ0 b0
  refine ⟨max L 2,?_⟩
  intro l hl A f d ne e
  letI := f
  letI := d
  letI := ne
  have c : 1<Fintype.card A := by rw [e]; omega
  obtain ⟨i,j,ij⟩ := Fintype.one_lt_card_iff_nontrivial.mp c |>.exists_pair_ne
  rw [thresholdBathResetCorner_pt]
  apply bathAntisymmetric_notPSD i j ij
  rw [e,show -γ*(1/2)=-γ/2 by ring]
  have h := hL l ((le_max_left _ _).trans hl)
  linarith only [h]

#print axioms thresholdBath_actual_half_NPT
#print axioms thresholdBath_PPT_one
#print axioms bathAntisymmetric_notPSD
end
end LeanSuite.PPTSlot
