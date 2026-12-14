import Suite.PPTActivationForwardTensorNorm
import Suite.PPTActivationForwardTensorMeasurement
import Suite.PPTActivationMoment
import Suite.PPTV24QuantSourceArrays
namespace PPTActivationForward
open LeanSuite.PPTSlot (tensorProductMatrix)
open PPTActivationEffects
open scoped Matrix Matrix.L2OpNorm NNReal ComplexOrder BigOperators
noncomputable section
set_option maxHeartbeats 2000000
variable {B X O : Type} [Fintype B] [DecidableEq B] [Nonempty B] [Fintype X] [Nonempty X] [Fintype O]

theorem matrix_projection_norm_le_one (P : Matrix B B ℂ) (p : OrthogonalProjection P) : ‖P‖≤1 := by
  have h := Matrix.l2_opNorm_conjTranspose_mul_self P
  rw [p.1.eq,p.2] at h
  by_contra! e
  have H := mul_lt_mul_of_pos_right e (lt_trans zero_lt_one e)
  linarith only [H,h]

theorem matrix_projection_word_norm_le_one :
    ∀ {r : ℕ} (P : Fin r→Matrix B B ℂ), (∀ i,OrthogonalProjection (P i)) →
      ‖PPTActivationPower.wordProduct r P‖≤1 := by
  intro r
  induction r with
  | zero =>
    intro P _
    exact le_of_eq (CStarRing.norm_one (E:=Matrix B B ℂ))
  | succ r ih =>
    intro P p
    simp only [PPTActivationPower.wordProduct]
    exact (norm_mul_le _ _).trans ((mul_le_mul (matrix_projection_norm_le_one _ (p 0))
      (ih _ (fun i=>p i.succ)) (norm_nonneg _) zero_le_one).trans_eq (one_mul _))

theorem actual_uniform_product_question_weight [Fintype X] [Nonempty X] (k : ℕ) :
    (∑ _ : Fin k→X,((Fintype.card X:ℝ)^k)⁻¹)=1 := by
  have h : (Fintype.card X:ℝ)≠0 := by exact_mod_cast Fintype.card_pos.ne'
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Fintype.card_fun,Fintype.card_fin,
    Nat.cast_pow,mul_inv_cancel₀ (pow_ne_zero _ h)]

theorem actual_arbitrary_tables_amplify
    (P : X→O→Matrix B B ℂ) (pP : ∀ x a,OrthogonalProjection (P x a)) (r : ℕ)
    (target : Fin (2^r)→X) (γ : ℝ) (γ1 : γ<1)
    (tight : ∀ a : Fin (2^r)→O,‖PPTActivationPower.wordProduct (2^r) (fun i=>P (target i) (a i))‖≤γ) :
    ∃ k : ℕ,0<k ∧ ∀ f : (Fin k→X)→(Fin k→O),
      ‖∑ x : Fin k→X,((((Fintype.card X:ℝ)^k)⁻¹:ℝ):ℂ)•
          tensorProductMatrix (fun i=>P (x i) (f x i))‖<1/6 := by
  classical
  let L : ℝ := Fintype.card X
  have L0 : 0<L := by dsimp [L]; exact_mod_cast Fintype.card_pos
  let β := 1-(1-γ)/L^(2^r)
  have β1 : β<1 := by
    dsimp [β]
    have h : 0<(1-γ)/L^(2^r) := div_pos (sub_pos.mpr γ1) (pow_pos L0 _)
    linarith only [h]
  obtain ⟨k,kγ⟩:=exists_pow_lt_of_lt_one (pow_pos (by norm_num : (0:ℝ)<1/6) (2^r)) β1
  have kpos : 0<k := by
    by_contra! hk
    have h0 : k=0 := Nat.le_zero.mp hk
    rw [h0,pow_zero] at kγ
    exact (not_lt_of_ge (pow_le_one₀ (by norm_num : (0:ℝ)≤1/6) (by norm_num))) kγ
  refine ⟨k,kpos,?_⟩
  intro f
  let P' (x : Fin k→X) := tensorProductMatrix (fun i=>P (x i) (f x i))
  have hlocal (u : Fin (2^r)→Fin k→X) : ‖PPTActivationPower.wordProduct (2^r) (P'∘u)‖≤
      ∏ j : Fin k,if (fun i=>u i j)=target then γ else 1 := by
    let V (i : Fin (2^r)) (j : Fin k) := P (u i j) (f (u i) j)
    change ‖PPTActivationPower.wordProduct (2^r) (fun i=>tensorProductMatrix (V i))‖≤_
    rw [word_product_tensor_commutes]
    refine (tensor_matrix_operator_norm_le_product _).trans ?_
    apply Finset.prod_le_prod (fun _ _=>norm_nonneg _)
    intro j _
    split_ifs with hj
    · have eq : (fun i=>V i j)=(fun i=>P (target i) (f (u i) j)) := by
        funext i
        exact congrArg (fun z=>P z (f (u i) j)) (congrFun hj i)
      rw [eq]
      exact tight _
    · exact matrix_projection_word_norm_le_one _ (fun i=>pP _ _)
  have h := PPTActivationMoment.uniform_mean_moment target γ P' hlocal
  let M : Matrix (Fin k→B) (Fin k→B) ℂ := (((L^k)⁻¹:ℝ):ℂ) • ∑ x,P' x
  have hm : M.PosSemidef := by
    apply PPTActivationEffects.nonneg_smul _ (inv_nonneg.mpr (pow_nonneg L0.le _))
    apply LeanSuite.PPTSlot.quant_source_psd_finite_sum
    intro x _
    have Pp : OrthogonalProjection (P' x) := tensor_projection _ (fun i=>pP _ _)
    simpa only [Pp.1.eq,Pp.2] using Matrix.posSemidef_conjTranspose_mul_self (P' x)
  have e : ((L^k)⁻¹:ℝ) • (∑ x,P' x)=M := by
    ext i j
    simp only [M,Matrix.smul_apply,Complex.real_smul,smul_eq_mul]
  change ‖((((L^k)⁻¹:ℝ)•∑ x,P' x)^2^r)‖≤β^k at h
  rw [e] at h
  have nh : ‖M^2^r‖=‖M‖^2^r := by
    simpa only [NNReal.coe_pow] using congrArg (fun x:ℝ≥0=>(x:ℝ))
      (IsSelfAdjoint.nnnorm_pow_two_pow (show IsSelfAdjoint M from hm.1) r)
  rw [nh] at h
  have lt : ‖M‖<1/6 := by
    by_cases hsmall : ‖M‖<1/6
    · exact hsmall
    · exact ((not_lt_of_ge (pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1/6) (le_of_not_gt hsmall) (2^r)))
        (h.trans_lt kγ)).elim
  rw [←Finset.smul_sum]
  exact lt

#print axioms actual_arbitrary_tables_amplify
end
end PPTActivationForward
