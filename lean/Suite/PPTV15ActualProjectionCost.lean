import Suite.PPTV15SimpleSpan
import Suite.PPTV15TensorPSD
import Suite.PPTV15PSDTraceNorm

namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators ComplexOrder
noncomputable section
variable {Q R F A B : Type} [Fintype Q] [Fintype R] [Fintype F] [Fintype A] [Fintype B]
variable [DecidableEq Q] [DecidableEq R] [DecidableEq F] [DecidableEq A] [DecidableEq B] [Nonempty F]
local notation "D" => (R→A)
local notation "L" => Q×R×R×F×F
local notation "form" => LeanSuite.GlueV10.form

/-- The exact uniform O(t⁻²) projector-marginal cost from the
manuscript's old O(t⁻¹) trace bound. The spanning vectors are chosen
once, and the number of tensor factors does not change the exponent. -/
theorem actual_two_slot_projection_cost (α : A→ℂ) (S : Q→Finset R)
    (U : Q→R→F→Submodule ℂ (A→ℂ))
    (P : L→Matrix D D ℂ) (hp : ∀ p, (P p).IsHermitian) (hi : ∀ p, P p*P p=P p)
    (hcols : ∀ p d, (fun a => P p a d)∈fullTestSpace α S U p)
    (X : ℝ→Matrix (A×B) (A×B) ℂ) (ε C : ℝ) (hC : 0≤C)
    (hX : ∀ t, 0<t → t≤ε → (X t).PosSemidef)
    (htr : ∀ t, 0<t → t≤ε → (X t).trace.re≤C/t)
    (hα : ∀ t, 0<t → t≤ε → form (bobMarginal (X t)) α α=1) :
    ∃ H : ℝ, 0≤H ∧ ∀ t, 0<t → t≤ε → t≤1 → ∀ p,
      ((P p)*bobMarginal (partyTensorPower (fun _ : R => X t))).trace.re≤H/t^2 := by
  classical
  obtain ⟨f,hf,hspan⟩ := twoSlot_finite_generator (R:=R) α
  let I := Fin (Module.finrank ℂ (Submodule.span ℂ (twoSlotWords (R:=R) α)))
  change I→(D→ℂ) at f
  choose g T hT hga hgf using hf
  have hcoeff (p : L) (d : D) : ∃ c : I→ℂ, ∑ i,c i•f i = (fun a => P p a d) :=
    hspan _ (fullTestSpace_le_twoSlot α S U p (hcols p d))
  choose c hc using hcoeff
  let K : ℝ := 1+∑ i : I, ∑ r : R, quadSize (g i r)
  have K0 : 0≤K := by
    dsimp [K]
    exact add_nonneg zero_le_one (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun r _ => quadSize_nonneg _)
  have KL (i : I) (r : R) : quadSize (g i r)≤K := by
    have q := Finset.single_le_sum
      (f := fun r : R => quadSize (g i r)) (fun r _ => quadSize_nonneg _) (Finset.mem_univ r)
    have w := Finset.single_le_sum
      (f := fun i : I => ∑ r : R, quadSize (g i r))
      (fun i _ => Finset.sum_nonneg fun r _ => quadSize_nonneg _) (Finset.mem_univ i)
    dsimp [K]
    linarith
  let M := max 1 (C*K)
  have M1 : 1≤M := le_max_left _ _
  let Fcs (p : L) : ℝ := ∑ j : D, ∑ i : I, ‖c p j i‖^2
  let H := (Fintype.card I:ℝ)*(∑ p, Fcs p)*M^2
  have F0 (p : L) : 0≤Fcs p := by
    dsimp [Fcs]
    positivity
  refine ⟨H,by dsimp [H]; positivity,fun t ht hte ht1 p => ?_⟩
  let Xp := partyTensorPower (fun _ : R => X t)
  have hx := hX t ht hte
  have hm : (bobMarginal (X t)).PosSemidef := by
    rw [bobMarginal_eq_marginalL]
    exact LeanSuite.GlueV10.marginalL_psd hx
  have hu (i : I) : (form (bobMarginal Xp) (f i) (f i)).re ≤ (M/t)^2 := by
    rw [hgf i]
    apply two_slot_marginal_cost _ (g i) (T i) (hT i) M t M1 ht ht1
    · intro r
      exact hm.2 _
    · intro r hr
      rw [hga i r hr,hα t ht hte]
    · intro r _
      calc
        _ ≤ (bobMarginal (X t)).trace.re*quadSize (g i r) :=
          psd_quad_le_trace_mul_norm _ hm _
        _ ≤ (C/t)*K := mul_le_mul
          (by rw [bobMarginal_trace]; exact htr t ht hte) (KL i r) (quadSize_nonneg _) (by positivity)
        _ = (C*K)/t := by ring
        _ ≤ M/t := div_le_div_of_nonneg_right (le_max_right _ _) ht.le
  have hxp := partyTensorPower_pos (fun _ : R => X t) (fun _ => hx)
  have hpX : (bobMarginal Xp).PosSemidef := by
    rw [bobMarginal_eq_marginalL]
    exact LeanSuite.GlueV10.marginalL_psd hxp
  have hproj := projection_trace_bound (bobMarginal Xp) (P p) hpX (hp p) (hi p)
    f (c p) (fun d => (hc p d).symm) ((M/t)^2) hu
  calc
    _ ≤ ((Fintype.card I:ℝ)*Fcs p)*(M/t)^2 := hproj
    _ ≤ ((Fintype.card I:ℝ)*(∑ p, Fcs p))*(M/t)^2 := by
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      exact mul_le_mul_of_nonneg_left (Finset.single_le_sum (fun p _ => F0 p) (Finset.mem_univ p)) (by positivity)
    _ = _ := by rw [div_pow,← mul_div_assoc]

#print axioms actual_two_slot_projection_cost
end
end LeanSuite.PPTSlot
