import Suite.PPTV24QuantSourceNextTrace
namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators ComplexOrder
open LeanSuite.GlueV10 (marginalL form)
noncomputable section
set_option maxHeartbeats 2200000
variable {A B P : Type} {k s : ℕ} [Fintype A] [Fintype B] [Fintype P]
local notation "L" => QuantNewLabel P k s
local notation "X" => QuantTestAssignment P k
local notation "F" => QuantSourceFilled P k s
local notation "C" => QuantSourceChoice P k s

def quantSourceTraceBoundConstant (P : Type) [Fintype P] (k s : ℕ) (M B : ℝ) : ℝ :=
  let l : ℝ := Fintype.card (QuantNewLabel P k s)
  let f : ℝ := Fintype.card (QuantSourceFilled P k s)
  let c : ℝ := Fintype.card (QuantSourceChoice P k s)
  let t : ℝ := Fintype.card (QuantTestAssignment P k)
  (l+f*l+M*(f*l^2*2+c*l*t*4))*B^2

theorem quant_source_next_trace_exponent30
    (x : A→ℂ) (u : P→Fin s→A→ℂ) (xr : ∀ i,star (x i)=x i) (ur : ∀ p j i,star (u p j i)=u p j i)
    (ord : X→ℕ) (R : Matrix (A×B) (A×B) ℂ) (pR : R.PosSemidef)
    (a : ℕ) (t M B₀ e : ℝ) (ht : 0<t) (ht1 : t≤1) (hM : 0≤M)
    (b1 : 1≤B₀) (e0 : 0≤e) (e1 : e≤1)
    (ax : (form (marginalL R) x x).re≤1)
    (err : ∀ p,(form (marginalL R) (quantTestDefect x u p) (quantTestDefect x u p)).re≤e)
    (arb : ∀ p j,(form (marginalL R) (u p j) (u p j)).re≤B₀*((t^a)⁻¹)^6) :
    (quantSourceNextOperator x u ord a t M R).trace.re≤
      quantSourceTraceBoundConstant P k s M B₀*((t^a)⁻¹)^30 := by
  classical
  let v : ℝ := (t^a)⁻¹
  let K := B₀*v^6
  let cL : ℝ := Fintype.card L
  let cF : ℝ := Fintype.card F
  let cC : ℝ := Fintype.card C
  let cX : ℝ := Fintype.card X
  have v1 : 1≤v := (one_le_inv₀ (pow_pos ht _)).mpr (pow_le_one₀ ht.le ht1)
  have v0 : 0≤v := zero_le_one.trans v1
  have K1 : 1≤K := by
    have h := one_le_pow₀ (n:=6) v1
    simpa only [K,one_mul] using mul_le_mul b1 h zero_le_one (zero_le_one.trans b1)
  have K0 : 0≤K := zero_le_one.trans K1
  have hp : K^2=B₀^2*v^12 := by dsimp [K]; ring
  have trace := quant_source_next_trace_actual_budget x u xr ur ord R pR a t M K e ht hM K1 e0 e1 ax err arb
  have E : K*e^k≤K^2 := calc
    _ ≤ K*1 := mul_le_mul_of_nonneg_left (pow_le_one₀ e0 e1) K0
    _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_left K1 K0]
  have p30 : K^2≤B₀^2*v^30 := by rw [hp]; exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ v1 (by decide)) (sq_nonneg _)
  have t1 : t^(18*a)≤1 := pow_le_one₀ ht.le ht1
  have coef : M/t^(18*a)=M*v^18 := by
    rw [div_eq_mul_inv,Nat.mul_comm,pow_mul,←inv_pow]
  have pA : cL*K^2≤cL*(B₀^2*v^30) := mul_le_mul_of_nonneg_left p30 (by dsimp [cL]; positivity)
  have pB : t^(18*a)*(cF*cL*K^2)≤cF*cL*(B₀^2*v^30) := by
    calc
      _ ≤ 1*(cF*cL*K^2) := mul_le_mul_of_nonneg_right t1 (by dsimp [cF,cL]; positivity)
      _ ≤ _ := by rw [one_mul]; exact mul_le_mul_of_nonneg_left p30 (by dsimp [cF,cL]; positivity)
  have pC : (M/t^(18*a))*(cF*cL^2*(2*K^2)+cC*cL*cX*4*(K*e^k))≤
      M*(cF*cL^2*2+cC*cL*cX*4)*(B₀^2*v^30) := by
    rw [coef]
    calc
      _ ≤ M*v^18*(cF*cL^2*(2*K^2)+cC*cL*cX*4*K^2) :=
        mul_le_mul_of_nonneg_left (add_le_add_left
          (mul_le_mul_of_nonneg_left E (by dsimp [cC,cL,cX]; positivity)) _) (mul_nonneg hM (pow_nonneg v0 _))
      _ = _ := by rw [hp]; ring
  change _ ≤ (cL+cF*cL+M*(cF*cL^2*2+cC*cL*cX*4))*B₀^2*v^30
  have agg := add_le_add (add_le_add pA pB) pC
  exact trace.trans (agg.trans_eq (by ring))

#print axioms quant_source_next_trace_exponent30
end
end LeanSuite.PPTSlot

