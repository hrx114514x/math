import Suite.PPTV24QuantDefectWitness

namespace LeanSuite.PPTSlot
open LeanSuite.GlueV10 (form marginalL)
open scoped Matrix BigOperators ComplexOrder
noncomputable section

/-- An explicit positive small t for the true finite family of
projected-zero tests. The number of separable summands never enters
the choice of the parameter. -/
theorem quant_source_small_parameter_entangled
    {A B Q I : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Nonempty B]
    [Fintype Q] [Fintype I] (R : ℝ→Matrix (A×B) (A×B) ℂ)
    (u : Q→I→A→ℂ) (P : Q→I→Matrix B B ℂ) (x : A→ℂ)
    (ph : ∀ q i,(P q i).IsHermitian) (pi : ∀ q i,P q i*P q i=P q i)
    (active : ∀ b : B→ℂ,b≠0→∃ q,∀ i,P q i*ᵥb≠0)
    (a : ℕ) (a0 : 0<a) (t₀ C : ℝ) (h₀ : 0<t₀) (C0 : 0≤C)
    (data : ∀ t : ℝ,0<t→t≤t₀→
      (R t).PosSemidef ∧ (∀ q i b,(R t)*ᵥprodVec (u q i) (P q i*ᵥb)=0) ∧
      (form (marginalL (R t)) x x).re=1 ∧
      (∀ q,(form (marginalL (R t)) (x-∑ i,u q i) (x-∑ i,u q i)).re≤C*t^a)) :
    ∃ t : ℝ,0<t ∧ t≤t₀ ∧ ¬productSeparable (R t) := by
  let b := (Fintype.card Q:ℝ)*C
  have b0 : 0≤b := by dsimp [b]; positivity
  let t := min (t₀/2) (min 1 (1/(2*(b+1))))
  have t0 : 0<t := lt_min (by positivity) (lt_min zero_lt_one (by positivity))
  have tT : t≤t₀ := (min_le_left _ _).trans (by linarith)
  have t1 : t≤1 := (min_le_right _ _).trans (min_le_left _ _)
  have tB : t≤1/(2*(b+1)) := (min_le_right _ _).trans (min_le_right _ _)
  have tp : t^a≤t := by
    simpa only [pow_one] using pow_le_pow_of_le_one t0.le t1 (show 1≤a by omega)
  have H : b*t^a<1 := by
    have X : t*(2*(b+1))≤1 := (le_div_iff₀ (by positivity)).mp tB
    have Z := mul_le_mul_of_nonneg_left tp b0
    nlinarith only [X,Z,t0.le]
  obtain ⟨p,z,v,h⟩ := data t t0 tT
  refine ⟨t,t0,tT,quant_exact_zeros_defect_witness _ p u P x ph pi z active v ?_⟩
  exact (Finset.sum_le_sum (fun q _=>h q)).trans_lt (by
    simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,b,mul_assoc] using H)

#print axioms quant_source_small_parameter_entangled
end
end LeanSuite.PPTSlot
