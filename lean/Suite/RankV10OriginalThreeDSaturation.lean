import Suite.RankEdgeEqualityDescent
import Suite.RankV10ArbitraryActualDescent
import Suite.RankV10ActualOldPureBasisCount
open scoped InnerProductSpace Matrix ComplexOrder
namespace PPTRank
set_option maxHeartbeats 3500000

/-- Exact old levels under saturation of the 3d bound. This is the actual descent part of the equality analysis, not a classification. -/
theorem literal_extreme_three_surplus_saturation_has_every_old_level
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
    (d : ℕ) (dimE : Module.finrank ℂ E=Module.finrank ℂ B+d)
    (sat : Module.finrank ℂ A=3*d) :
    ∀ t≤d, ∃ U : Submodule ℂ A, Module.finrank ℂ U=d+2*t ∧ surplus C U=t := by
  let P (m s : ℕ) : Prop := ∃ U : Submodule ℂ A, Module.finrank ℂ U=m ∧ surplus C U=s
  have stop (m : ℕ) (hm : P m 0) : m≤d := by
    obtain ⟨U,rfl,hU⟩ := hm
    exact literal_extreme_zero_surplus_old_first_dimension_le_surplus C Cp g fullA fullB
      U hU a b X hX extreme hRank d dimE
  have step (m s : ℕ) (hm : P m s) (hs : 0<s) :
      ∃ m' s', P m' s' ∧ CompressionStep m s m' s' := by
    obtain ⟨U,rfl,rfl⟩ := hm
    obtain ⟨V,_,hV⟩ := actual_positive_surplus_step_on_first_subspace C _ g U hs
    exact ⟨_,_,⟨V,rfl,rfl⟩,hV⟩
  have H := descent_bound (P:=P) d stop step (Module.finrank ℂ A) (surplus C ⊤) ⟨⊤,finrank_top ℂ A,rfl⟩
  have hV : zeroFiber C ⊤=⊥ := by
    refine le_antisymm ?_ bot_le
    intro b hb
    rw [Submodule.mem_bot]
    exact fullB b fun a => mem_zeroFiber.mp hb a (Submodule.mem_top)
  have hS : surplus C ⊤ ≤ d := by
    unfold surplus localRankB
    rw [hV,finrank_bot,Nat.sub_zero]
    have hdim := Submodule.finrank_le (gramSpan C ⊤ ⊤)
    omega
  have hsd : surplus C ⊤=d := by omega
  have hTop : P (d+2*d) d := ⟨⊤,by rw [finrank_top,sat]; omega,hsd⟩
  exact edge_equality_all_surpluses stop step d hTop

#print axioms literal_extreme_three_surplus_saturation_has_every_old_level

end PPTRank
