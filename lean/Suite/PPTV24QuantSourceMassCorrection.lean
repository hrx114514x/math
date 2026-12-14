import Suite.PPTV24QuantSourceLRawMass
import Suite.PPTV24QuantSourcePositiveTrace
import Suite.PPTV24QuantSourceNextOperator
import Suite.PPTV24QuantPairFormNearOne
import Suite.PPTV22TraceDominates
namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators Kronecker ComplexOrder
open LeanSuite.GlueV10 (form marginalL form_smulM form_subM)
noncomputable section
set_option maxHeartbeats 2400000
variable {A B P : Type} {k s : ℕ} [Fintype A] [Fintype B] [Fintype P]
local notation "X" => QuantTestAssignment P k
local notation "L" => QuantNewLabel P k s
local notation "I" => QuantSlot k
local notation "D" => (I→A)
local notation "Y" => (I→B)

theorem quant_source_form_energy_by_trace {J : Type} [Fintype J] [DecidableEq J]
    (W : Matrix J J ℂ) (p : W.PosSemidef) (v : J→ℂ) :
    (form W v v).re≤W.trace.re*quadSize v := by
  have h := (Complex.nonneg_iff.mp ((psd_trace_ceiling W p).2 v)).1
  change 0≤(form (W.trace • (1 : Matrix J J ℂ)-W) v v).re at h
  simp only [form_subM,form_smulM,form_one_real,Complex.sub_re,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero] at h
  linarith only [h]

theorem quant_source_test_mask_quad_bound (p : X) :
    quadSize (quantSourceTestMask (s:=s) p)≤(Fintype.card L:ℝ) := by
  classical
  unfold quadSize quantSourceTestMask quantSourceTestVector
  simpa only [mul_one] using quant_source_const_bound_finite_sum (T:=L)
    (fun l=>Complex.normSq (if l.1=p then 1 else 0)) 1 (fun l=>by dsimp only; split_ifs <;> simp)

theorem quant_source_psd_test_mass_bound (R : Matrix (D×Y) (D×Y) ℂ)
    (C : Matrix (L×D) (L×D) ℂ) (pR : R.PosSemidef) (pC : C.PosSemidef) (p q : X) :
    ‖quantSourceTestMass R C (quantSourceTestMask p) (quantSourceTestMask q)‖≤
      (Fintype.card L:ℝ)*(entryContract C R).trace.re := by
  classical
  let K := entryContract C R
  let W := marginalL K
  have ps := entryContract_psd C R pC pR
  have pW := LeanSuite.GlueV10.marginalL_psd ps
  have tr : W.trace=K.trace := link_input_marginal_trace _
  have W0 : 0≤W.trace.re :=
    (Complex.nonneg_iff.mp (trace_psd_complex_nonneg W pW)).1
  let n : ℝ := Fintype.card L
  have n0 : 0≤n := by dsimp [n]; positivity
  have H (p : X) : (form W (quantSourceTestMask p) (quantSourceTestMask p)).re≤W.trace.re*n :=
    (quant_source_form_energy_by_trace W pW _).trans
      (mul_le_mul_of_nonneg_left (quant_source_test_mask_quad_bound p) W0)
  unfold quantSourceTestMass
  change ‖form W (quantSourceTestMask p) (quantSourceTestMask q)‖≤n*K.trace.re
  refine (quantitative_form_Cauchy W pW _ _).trans ?_
  rw [←tr,mul_comm n]
  exact (mul_le_mul (Real.sqrt_le_sqrt (H p)) (Real.sqrt_le_sqrt (H q))
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).trans_eq (Real.mul_self_sqrt (mul_nonneg W0 n0))

theorem quant_source_D0_mask_mass_zero (R : Matrix (D×Y) (D×Y) ℂ)
    (x : A→ℂ) (u : P→Fin s→A→ℂ) (p q : X) :
    quantSourceTestMass R (quantSourceD0 x u) (quantSourceTestMask p) (quantSourceTestMask q)=0 := by
  classical
  unfold quantSourceTestMass quantSourceTestMask form
  rw [quant_source_D0_no_marginal_test_contribution,dotProduct_zero]

theorem quant_source_next_marginal_correction (R : Matrix (A×B) (A×B) ℂ) (pR : R.PosSemidef)
    (x : A→ℂ) (u : P→Fin s→A→ℂ) (ord : X→ℕ) (a : ℕ) (t M : ℝ) (ht : 0<t) (hM : 0≤M)
    (p q : X) :
    let T := partyTensorPower (fun _ : I=>R)
    let c := quantSourceTestMask (s:=s) p
    let d := quantSourceTestMask (s:=s) q
    ‖form (marginalL (quantSourceNextOperator x u ord a t M R)) c d -
      quantSourceTestMass T (quantSourceL x u ord) c d‖≤
      t^(18*a)*((Fintype.card L:ℝ)*(entryContract (quantSourceU x u) T).trace.re)+
      (M/t^(18*a))*((Fintype.card L:ℝ)*(entryContract (quantSourceE x u) T).trace.re) := by
  classical
  dsimp only
  let T := partyTensorPower (fun _ : I=>R)
  let c := quantSourceTestMask (s:=s) p
  let d := quantSourceTestMask (s:=s) q
  change ‖quantSourceTestMass T (quantSourceCompletion x u ord a t M) c d -
    quantSourceTestMass T (quantSourceL x u ord) c d‖≤_
  unfold quantSourceCompletion quantSourceCompleted
  simp only [quant_source_test_mass_add,quant_source_test_mass_smul,c,d,
    quant_source_D0_mask_mass_zero,zero_add]
  let aL := quantSourceTestMass T (quantSourceL x u ord) c d
  let aU := ((t^(18*a):ℝ):ℂ)*quantSourceTestMass T (quantSourceU x u) c d
  let aE := ((M/t^(18*a):ℝ):ℂ)*quantSourceTestMass T (quantSourceE x u) c d
  change ‖aL+aU+aE-aL‖≤_
  rw [show aL+aU+aE-aL=aU+aE by ring]
  have pT : T.PosSemidef := partyTensorPower_pos _ (fun _=>pR)
  obtain ⟨pu,_,pe⟩ := quant_source_gram_arrays_pos (k:=k) x u
  refine (norm_add_le _ _).trans ?_
  simp only [aU,aE,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg ht.le _),
    abs_of_nonneg (div_nonneg hM (pow_nonneg ht.le _))]
  exact add_le_add
    (mul_le_mul_of_nonneg_left (quant_source_psd_test_mass_bound T _ pT pu _ _) (pow_nonneg ht.le _))
    (mul_le_mul_of_nonneg_left (quant_source_psd_test_mass_bound T _ pT pe _ _) (div_nonneg hM (pow_nonneg ht.le _)))

#print axioms quant_source_next_marginal_correction
end
end LeanSuite.PPTSlot

