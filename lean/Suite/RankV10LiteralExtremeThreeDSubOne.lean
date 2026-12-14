import Suite.RankV10LiteralExtremeSurplusOneNoSaturation
import Suite.RankV10OriginalThreeDTerminal
namespace PPTRank
open scoped InnerProductSpace Matrix ComplexOrder
set_option maxHeartbeats 1900000

/-- The original dimension descent, retaining the one-debit gain
from the unsaturated surplus-one stopping level. -/
theorem actual_descent_one_debit_from_surplus_one
    {P : ℕ→ℕ→Prop} (d : ℕ)
    (stop0 : ∀ m,P m 0→m≤d)
    (stop1 : ∀ m,P m 1→m≤d+1)
    (step : ∀ m s,P m s→0<s→∃ m' s',P m' s'∧CompressionStep m s m' s') :
    ∀ s m,P m s→0<s→m≤d+2*s-1 := by
  intro s
  induction s using Nat.strong_induction_on with
  | h s ih =>
    intro m hm hs
    by_cases h₁ : s=1
    · subst s
      have H := stop1 m hm
      omega
    · obtain ⟨m',s',hP,hDim,hDrop,hCost⟩ := step m s hm hs
      by_cases hz : s'=0
      · subst s'
        have H := stop0 m' hP
        omega
      · have H := ih s' hDrop m' hP (by omega)
        omega

/-- Literal extreme PPT rank bound with a verified one-unit gain over
the arbitrary edge bound. This is not the remaining two-unit claim. -/
theorem literal_extreme_ppt_first_dimension_le_three_surplus_sub_one
    {A B E E' I₀ J₀ : Type} [Fintype I₀] [Fintype J₀]
    [NormedAddCommGroup A] [NormedSpace ℂ A] [FiniteDimensional ℂ A]
    [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup E'] [InnerProductSpace ℂ E'] [FiniteDimensional ℂ E']
    (C : A→ₗ[ℂ] B→ₗ[ℂ] E) (Cp : A→ₛₗ[starRingEnd ℂ] B→ₗ[ℂ] E')
    (g : CrossGram (fun a b => C a b) (fun a b => Cp a b))
    (fullA : ∀ a,(∀ b,C a b=0)→a=0) (fullB : ∀ b,(∀ a,C a b=0)→b=0)
    (noRows : NoMatchedProductRow (fun a b => C a b) (fun a b => Cp a b))
    (d : ℕ) (hd : 2≤d) (dimE : Module.finrank ℂ E=Module.finrank ℂ B+d)
    (hSurp : surplus C ⊤=d)
    (a : Basis I₀ ℂ A) (b : Basis J₀ ℂ B) (X : Matrix (I₀×J₀) (I₀×J₀) ℂ)
    (hX : X=actualGramMatrix (fun p : I₀×J₀ => C (a p.1) (b p.2)))
    (extreme : ∀ Y Z,Y+Z=X → Y.PosSemidef → (partialFirst Y).PosSemidef →
      Z.PosSemidef → (partialFirst Z).PosSemidef → ∃ r : ℝ,0≤r ∧ Y=(r:ℂ) • X) :
    Module.finrank ℂ A≤3*d-1 := by
  let P (m s : ℕ) : Prop := ∃ U : Submodule ℂ A,Module.finrank ℂ U=m ∧ surplus C U=s
  have stop0 (m : ℕ) (hP : P m 0) : m≤d := by
    obtain ⟨U,rfl,hs⟩ := hP
    exact row_exclusion_zero_surplus_old_first_dimension_le_surplus C (fun a => Cp a)
      g fullA fullB U hs noRows d dimE
  have stop1 (m : ℕ) (hP : P m 1) : m≤d+1 := by
    obtain ⟨U,rfl,hs⟩ := hP
    exact literal_extreme_surplus_one_first_dimension_le_d_succ C Cp g fullA fullB
      noRows d hd dimE U hs a b X hX extreme
  have step (m s : ℕ) (hp : P m s) (hs : 0<s) :
      ∃ m' s',P m' s'∧CompressionStep m s m' s' := by
    obtain ⟨U,rfl,rfl⟩ := hp
    obtain ⟨V,_,hV⟩ := actual_positive_surplus_step_on_first_subspace C _ g U hs
    exact ⟨_,_,⟨V,rfl,rfl⟩,hV⟩
  have H := actual_descent_one_debit_from_surplus_one d stop0 stop1 step d
    (Module.finrank ℂ A) ⟨⊤,finrank_top ℂ A,hSurp⟩ (by omega)
  omega

#print axioms literal_extreme_ppt_first_dimension_le_three_surplus_sub_one
end PPTRank
