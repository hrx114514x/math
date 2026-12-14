import Suite.PPTV24QuantSourceMassCorrection
import Suite.PPTV24QuantSourceLNearOne
import Suite.PPTV24QuantSourceFilledCost
import Suite.PPTV15TensorMarginal
namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators Kronecker ComplexOrder
open LeanSuite.GlueV10 (form marginalL)
noncomputable section
set_option maxHeartbeats 2200000
variable {A B P : Type} {s : ℕ} [Fintype A] [Fintype B] [Fintype P]
local notation "X" => QuantTestAssignment P 32
local notation "L" => QuantNewLabel P 32 s
local notation "I" => QuantSlot 32
local notation "F" => QuantSourceFilled P 32 s
local notation "C" => QuantSourceChoice P 32 s

def quantSourceMassConstant (P : Type) [Fintype P] (s : ℕ) (M B H : ℝ) : ℝ :=
  let nL : ℝ := Fintype.card (QuantNewLabel P 32 s)
  let nF : ℝ := Fintype.card (QuantSourceFilled P 32 s)
  let nC : ℝ := Fintype.card (QuantSourceChoice P 32 s)
  let nX : ℝ := Fintype.card (QuantTestAssignment P 32)
  9*H^16+nL*(nF*nL*B^2+M*(nC*nL*nX*4)*B*H^32)

theorem quant_source_next_test_mass_exponent6
    (R : Matrix (A×B) (A×B) ℂ) (rPSD : R.PosSemidef)
    (x : A→ℂ) (u : P→Fin s→A→ℂ) (xr : ∀ i,star (x i)=x i) (ur : ∀ p j i,star (u p j i)=u p j i)
    (an : form (marginalL R) x x=1)
    (ord : X→ℕ) (oi : Function.Injective ord) (a : ℕ) (t M B₀ H : ℝ)
    (ht : 0<t) (ht1 : t≤1) (hM : 0≤M) (b1 : 1≤B₀) (hH : 0≤H)
    (e1 : H*t^a≤1) (es : 3*(H*t^a)^16≤1)
    (err : ∀ p,(form (marginalL R) (quantTestDefect x u p) (quantTestDefect x u p)).re≤H*t^a)
    (arb : ∀ p j,(form (marginalL R) (u p j) (u p j)).re≤B₀*((t^a)⁻¹)^6) (p q : X) :
    ‖form (marginalL (quantSourceNextOperator x u ord a t M R)) (quantSourceTestMask p) (quantSourceTestMask q)-1‖≤
      quantSourceMassConstant P s M B₀ H*t^(6*a) := by
  classical
  let v : ℝ := t^a
  let K : ℝ := B₀*v⁻¹^6
  let e : ℝ := H*v
  let cL : ℝ := Fintype.card L
  let cF : ℝ := Fintype.card F
  let cC : ℝ := Fintype.card C
  let cX : ℝ := Fintype.card X
  let W := marginalL R
  let T := partyTensorPower (fun _ : I=>R)
  let m := quantSourceTestMass T (quantSourceL x u ord) (quantSourceTestMask p) (quantSourceTestMask q)
  have hv : 0<v := pow_pos ht _
  have hv1 : v≤1 := pow_le_one₀ ht.le ht1
  have e0 : 0≤e := mul_nonneg hH hv.le
  have K1 : 1≤K := by
    have h := one_le_pow₀ (n:=6) ((one_le_inv₀ hv).mpr hv1)
    simpa only [K,one_mul] using mul_le_mul b1 h zero_le_one (zero_le_one.trans b1)
  have wt : marginalL T=tensorProductMatrix (fun _ : I=>W) := partyTensor_marginal _
  have wP := LeanSuite.GlueV10.marginalL_psd rPSD
  have ax : (form W x x).re≤1 := by simp [W,an]
  have aff (w : F) :
      (form (marginalL T) (quantSourceFilledVec x u w) (quantSourceFilledVec x u w)).re≤K^2 := by
    rw [wt]
    exact quant_source_filled_squared_cost_actual W wP x u e K e1 K1 ax err arb w
  have afe (w : C) (q : X) (g : QuantGroup) (hn : w.2.1≠g) :
      (form (marginalL T) (quantSourceDefectVec x u w q g) (quantSourceDefectVec x u w q g)).re≤K*e^32 := by
    rw [wt]
    exact quant_source_defect_squared_cost_actual W wP x u e K e0 e1 K1 ax err arb w q g hn
  obtain ⟨pu,_,pe⟩ := quant_source_literal_positive_arrays_trace_bounds x u xr ur T (K^2) (K*e^32)
    (sq_nonneg _) (mul_nonneg (zero_le_one.trans K1) (pow_nonneg e0 _)) aff afe
  have rel := quant_source_next_marginal_correction R rPSD x u ord a t M ht hM p q
  have hm : ‖m-1‖≤9*e^16 := quant_source_L_actual_test_mass_near_one R rPSD x u xr ur an e e0 e1 es err ord oi p q
  have h18 : t^(18*a)=v^18 := by rw [Nat.mul_comm,pow_mul]
  have h6 : t^(6*a)=v^6 := by rw [Nat.mul_comm,pow_mul]
  have hac : 0≤cL := by dsimp [cL]; positivity
  have hb : 0≤B₀ := zero_le_one.trans b1
  have hU : t^(18*a)*(cL*(cF*cL*K^2))=v^6*(cL*(cF*cL*B₀^2)) := by
    rw [h18]
    dsimp only [K]
    field_simp [hv.ne']
    ring
  have hE : (M/t^(18*a))*(cL*(cC*cL*cX*4*(K*e^32)))=
      v^8*(cL*(M*(cC*cL*cX*4)*B₀*H^32)) := by
    rw [h18]
    dsimp only [K,e]
    field_simp [hv.ne']
    ring
  have ep : 9*e^16≤9*H^16*v^6 := by
    have f : v^16≤v^6 := pow_le_pow_of_le_one hv.le hv1 (by decide)
    dsimp only [e]
    rw [mul_pow,←mul_assoc]
    exact mul_le_mul_of_nonneg_left f (by positivity)
  have E : v^8*(cL*(M*(cC*cL*cX*4)*B₀*H^32))≤v^6*(cL*(M*(cC*cL*cX*4)*B₀*H^32)) :=
    mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hv.le hv1 (by decide)) (by dsimp [cL,cC,cX]; positivity)
  change ‖form _ _ _-1‖≤_
  rw [show form (marginalL (quantSourceNextOperator x u ord a t M R))
      (quantSourceTestMask p) (quantSourceTestMask q)-1 =
      (form (marginalL (quantSourceNextOperator x u ord a t M R))
      (quantSourceTestMask p) (quantSourceTestMask q)-m)+(m-1) by ring]
  have u := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left pu hac) (pow_nonneg ht.le (18*a))
  have ee := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left pe hac) (div_nonneg hM (pow_nonneg ht.le (18*a)))
  have rr := rel.trans (add_le_add (u.trans_eq hU) ((ee.trans_eq hE).trans E))
  refine (norm_add_le _ _).trans ((add_le_add rr (hm.trans ep)).trans_eq ?_)
  rw [h6]
  change _=(9*H^16+cL*(cF*cL*B₀^2+M*(cC*cL*cX*4)*B₀*H^32))*v^6
  ring

#print axioms quant_source_next_test_mass_exponent6
end
end LeanSuite.PPTSlot

