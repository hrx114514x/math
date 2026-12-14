import Suite.PPTV15OrdinaryProjection
import Suite.PPTV15OrdinaryWordFromOld
import Suite.PPTV15PairedContraction

namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators Kronecker ComplexOrder
noncomputable section
variable {I R A B : Type} [Fintype I] [Fintype R] [Fintype A] [Fintype B]
variable [DecidableEq R] [DecidableEq A] [DecidableEq B]
local notation "D" => (R→A)
local notation "Y" => (R→B)
local notation "M" => Matrix D D ℂ
local notation "form" => LeanSuite.GlueV10.form

/-- Actual ordinary-pair error exponent for one label. This composes
the original one-marked-slot estimate, actual finite spanning words,
product Bob projections, and Choi block domination. The only two old
quantitative assumptions are O(t⁻¹) trace and O(t^N) marked-pair
expectation; the actual supported diagonal block has O(t⁻³) norm. -/
theorem actual_ordinary_pair_decay
    (α : A→ℂ) (a : I→R→A→ℂ) (r s : I→R) (hrs : ∀ i, r i≠s i)
    (ha : ∀ i j, j≠r i → j≠s i → a i j=α)
    (P : M) (hP : P.IsHermitian) (hPi : P*P=P)
    (Q : R→Matrix B B ℂ) (hQ : ∀ j, (Q j).IsHermitian) (hQi : ∀ j, Q j*Q j=Q j)
    (Pold : I→Matrix A A ℂ) (hPold : ∀ i, (Pold i).IsHermitian)
    (hPoldi : ∀ i, Pold i*Pold i=Pold i) (hfix : ∀ i, Pold i*ᵥa i (r i)=a i (r i))
    (c : D→I→ℂ) (hc : ∀ d, (fun x => P x d)=∑ i,c d i•tensorProductVec (a i))
    (X : ℝ→Matrix (A×B) (A×B) ℂ) (A₁ : ℝ→M) (ε C₀ C₁ K : ℝ)
    (hC₀ : 0≤C₀) (hC₁ : 0≤C₁) (hK : 0≤K) (N : ℕ)
    (hX : ∀ t, 0<t → t≤ε → (X t).PosSemidef)
    (hα : ∀ t, 0<t → t≤ε → form (bobMarginal (X t)) α α=1)
    (htr : ∀ t, 0<t → t≤ε → (X t).trace.re≤C₁/t)
    (hpair : ∀ t, 0<t → t≤ε → ∀ i, ((Pold i ⊗ₖ Q (r i))*X t).trace.re≤C₀*t^N)
    (hA : ∀ t, 0<t → t≤ε → (A₁ t).IsHermitian ∧ (A₁ t)ᵀ=A₁ t ∧ P*A₁ t*P=A₁ t ∧
      entryMass (A₁ t)≤K/t^3) :
    ∃ H : ℝ, 0≤H ∧ ∀ t, 0<t → t≤ε →
      ((tensorProductMatrix Q)*contractLocal (A₁ t) (partyTensorPower fun _ : R => X t)).trace.re
        ≤ H*(t^N/t^4) := by
  classical
  let z (i : I) (y : Y) (p : A×B) := a i (r i) p.1*Q (r i) p.2 (y (r i))
  let D₀ (i : I) (y : Y) := (entryMass (pairOuter (z i y) (z i y))*C₀)*(C₁*quadSize (a i (s i)))
  let D₁ := ∑ i : I, ∑ y : Y, D₀ i y
  let H := K*(ordinaryCoeffMass (B:=B) c*D₁)
  have dpos (i : I) (y : Y) : 0≤D₀ i y :=
    mul_nonneg (mul_nonneg (entryMass_nonneg _) hC₀) (mul_nonneg hC₁ (quadSize_nonneg _))
  have dBound (i : I) (y : Y) : D₀ i y≤D₁ := by
    have e := Finset.single_le_sum (f := fun y : Y => D₀ i y) (fun y _ => dpos i y) (Finset.mem_univ y)
    exact e.trans (Finset.single_le_sum (f := fun i : I => ∑ y : Y,D₀ i y)
      (fun i _ => Finset.sum_nonneg fun y _ => dpos i y) (Finset.mem_univ i))
  have co0 : 0≤ordinaryCoeffMass (B:=B) c := by
    unfold ordinaryCoeffMass
    positivity
  have d10 : 0≤D₁ := Finset.sum_nonneg (fun i _ => Finset.sum_nonneg fun y _ => dpos i y)
  refine ⟨H,mul_nonneg hK (mul_nonneg co0 d10),fun t ht hte => ?_⟩
  let W := partyTensorPower (fun _ : R => X t)
  have wPSD : W.PosSemidef := partyTensorPower_pos _ (fun _ => hX t ht hte)
  have q0 (j : R) : (Q j).PosSemidef := by
    have e : (Q j)ᴴ*Q j=Q j := by rw [(show (Q j)ᴴ=Q j from hQ j),hQi]
    rw [← e]
    exact Matrix.posSemidef_conjTranspose_mul_self _
  have QB : (tensorProductMatrix Q).PosSemidef := tensorProductMatrix_pos Q q0
  have hw (i : I) (y : Y) :
      (form W (tensorProductVec_regroup_factor (a i) (fun j k => Q j k (y j)))
        (tensorProductVec_regroup_factor (a i) (fun j k => Q j k (y j)))).re ≤ D₁*(t^N/t) := by
    have h := ordinary_word_cost_from_old (X t) (hX t ht hte) α (a i) Q hQ hQi
      (Pold i) (hPold i) (hPoldi i) (r i) (s i) (hrs i) (hfix i) (hα t ht hte)
      (ha i) t C₀ C₁ N ht hC₀ hC₁ (hpair t ht hte i) (htr t ht hte) y
    exact h.trans (mul_le_mul_of_nonneg_right (dBound i y) (by positivity))
  have hpB := ordinary_projection_trace_from_words W wPSD P hP hPi Q hQ hQi a c hc _ hw
  obtain ⟨Aher,Atr,Asp,Abd⟩ := hA t ht hte
  calc
    _ ≤ (K/t^3)*((P ⊗ₖ tensorProductMatrix Q)*W).trace.re :=
      paired_contract_supported_bound P (A₁ t) (tensorProductMatrix Q) W hP hPi Aher Atr Asp QB wPSD _ Abd
    _ ≤ (K/t^3)*(ordinaryCoeffMass (B:=B) c*(D₁*(t^N/t))) :=
      mul_le_mul_of_nonneg_left hpB (by positivity)
    _ = _ := by
      dsimp [H]
      field_simp [ne_of_gt ht] <;> ring

#print axioms actual_ordinary_pair_decay
end
end LeanSuite.PPTSlot
