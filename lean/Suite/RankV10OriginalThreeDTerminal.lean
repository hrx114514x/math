import Suite.RankV10OriginalThreeD
open scoped InnerProductSpace Matrix ComplexOrder
namespace PPTRank
set_option maxHeartbeats 4800000
/-- The terminal old compression pays both a surplus budget and a second-coordinate budget. -/
theorem literal_extreme_ppt_first_dimension_le_min_terminal_budget
    {A B E E' I₀ J₀ : Type} [Fintype I₀] [Fintype J₀]
    [AddCommGroup A] [Module ℂ A] [FiniteDimensional ℂ A]
    [AddCommGroup B] [Module ℂ B] [FiniteDimensional ℂ B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup E'] [InnerProductSpace ℂ E'] [FiniteDimensional ℂ E']
    (C : A →ₗ[ℂ] B →ₗ[ℂ] E) (Cp : A → B →ₗ[ℂ] E')
    (g : CrossGram (fun a b => C a b) (fun a b => Cp a b))
    (fullA : ∀ a, (∀ b, C a b=0) → a=0)
    (fullB : ∀ b, (∀ a, C a b=0) → b=0)
    (a : Basis I₀ ℂ A) (b : Basis J₀ ℂ B) (X : Matrix (I₀×J₀) (I₀×J₀) ℂ)
    (hX : X=actualGramMatrix (fun p : I₀×J₀ => C (a p.1) (b p.2)))
    (extreme : ∀ Y Z, Y+Z=X → Y.PosSemidef → (partialFirst Y).PosSemidef →
      Z.PosSemidef → (partialFirst Z).PosSemidef → ∃ r : ℝ, 0 ≤ r ∧ Y=(r:ℂ) • X)
    (hRank : 2 ≤ Module.finrank ℂ (LinearMap.range X.mulVecLin))
    (d : ℕ) (dimE : Module.finrank ℂ E=Module.finrank ℂ B+d) :
    Module.finrank ℂ A ≤ min d (Module.finrank ℂ B / 2)+2*surplus C ⊤ := by
  let P (m s : ℕ) : Prop := ∃ U : Submodule ℂ A, Module.finrank ℂ U=m ∧ surplus C U=s
  have stop (m : ℕ) (hm : P m 0) : m≤min d (Module.finrank ℂ B / 2) := by
    obtain ⟨U,rfl,hU⟩ := hm
    apply le_min
    · exact literal_extreme_zero_surplus_old_first_dimension_le_surplus C Cp g fullA fullB
        U hU a b X hX extreme hRank d dimE
    · have H := literal_extreme_zero_surplus_old_second_dimension_at_least_twice_first
        C Cp g fullA U hU a b X hX extreme hRank
      unfold localRankB at H
      omega
  have step (m s : ℕ) (hm : P m s) (hs : 0<s) :
      ∃ m' s', P m' s' ∧ CompressionStep m s m' s' := by
    obtain ⟨U,rfl,rfl⟩ := hm
    obtain ⟨V,_,hV⟩ := actual_positive_surplus_step_on_first_subspace C _ g U hs
    exact ⟨_,_,⟨V,rfl,rfl⟩,hV⟩
  exact descent_bound (P:=P) (min d (Module.finrank ℂ B / 2)) stop step
    (Module.finrank ℂ A) (surplus C ⊤) ⟨⊤,finrank_top ℂ A,rfl⟩

#print axioms literal_extreme_ppt_first_dimension_le_min_terminal_budget
end PPTRank
