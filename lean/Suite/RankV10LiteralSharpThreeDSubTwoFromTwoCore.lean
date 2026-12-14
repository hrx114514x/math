import Suite.RankV10LiteralSharpStopOneFromTwoCore
import Suite.RankV10ActualSharpSurplusTwoStop
namespace PPTRank
open scoped InnerProductSpace Matrix ComplexOrder
set_option maxHeartbeats 4400000

/-- The literal surplus-one stopping theorem, reducing only to the
genuine retained first-rank-two branch. The supplied branch is
on the exact effective compression constructed inside this proof,
not on an unproved rank, grouping, or geometry certificate. -/
theorem literal_sharp_three_d_sub_two_from_actual_two_core
    {A B E E' I₀ J₀ : Type} [Fintype I₀] [Fintype J₀]
    [NormedAddCommGroup A] [NormedSpace ℂ A] [FiniteDimensional ℂ A]
    [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup E'] [InnerProductSpace ℂ E'] [FiniteDimensional ℂ E']
    (C : A→ₗ[ℂ] B→ₗ[ℂ] E) (Cp : A→ₛₗ[starRingEnd ℂ] B→ₗ[ℂ] E')
    (g : CrossGram (fun a b=>C a b) (fun a b=>Cp a b))
    (fullA : ∀ a,(∀ b,C a b=0)→a=0) (fullB : ∀ b,(∀ a,C a b=0)→b=0)
    (noRows : NoMatchedProductRow (fun a b=>C a b) (fun a b=>Cp a b))
    (d : ℕ) (hd : 2≤d) (dimE : Module.finrank ℂ E=Module.finrank ℂ B+d)
    (top : surplus C ⊤=d)
    (a : Basis I₀ ℂ A) (b : Basis J₀ ℂ B) (X : Matrix (I₀×J₀) (I₀×J₀) ℂ)
    (hX : X=actualGramMatrix (fun p : I₀×J₀=>C (a p.1) (b p.2)))
    (extreme : ∀ Y Z,Y+Z=X → Y.PosSemidef → (partialFirst Y).PosSemidef →
      Z.PosSemidef → (partialFirst Z).PosSemidef → ∃ r : ℝ,0≤r ∧ Y=(r:ℂ) • X)
    (stopTwo : ∀ (U : Submodule ℂ A),surplus C U=1→Module.finrank ℂ U=d+1→
      ∀ (P : ActualPureSecondPeeling (C.comp U.subtype))
        (T : Submodule ℂ U) (S : Submodule ℂ E)
        (f : U→ₗ[ℂ] T) (D : T→ₗ[ℂ] P.retained→ₗ[ℂ] S) (Dp : T→ₛₗ[starRingEnd ℂ] P.retained→ₗ[ℂ] E'),
        Function.Surjective f→
        (∀ u : U,∀ z : P.retained,(D (f u) z:E)=C u z)→
        CrossGram (fun a b=>D a b) (fun a b=>Dp a b)→
        (∀ a,(∀ b,D a b=0)→a=0)→ (∀ b,(∀ a,D a b=0)→b=0)→
        (∀ b : P.retained,b≠0→2≤Module.finrank ℂ (LinearMap.range (D.flip b)))→
        gramSpan D ⊤ ⊤=⊤→Module.finrank ℂ S=Module.finrank ℂ P.retained+1→
        Module.finrank ℂ T=2→Module.finrank ℂ U≤d) :
    Module.finrank ℂ A≤3*d-2 := by
  exact literal_three_d_sub_two_of_surplus_one_stop C Cp g fullA fullB noRows d hd dimE top
    (literal_sharp_surplus_one_stop_from_actual_two_core C Cp g fullA fullB noRows d hd dimE top a b X hX extreme stopTwo)

#print axioms literal_sharp_three_d_sub_two_from_actual_two_core
end PPTRank
