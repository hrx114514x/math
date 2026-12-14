import Suite.PPTActivationSchmidtPadding
import Suite.PPTActivationParallelRepetition
import Suite.PPTActivationRazRates
namespace PPTActivationSchmidt
open LeanSuite.PPTSlot
open PPTActivationFiniteGame
open PPTActivationEncoding (sumPairPadding)
open scoped Matrix Kronecker ComplexOrder BigOperators
noncomputable section
set_option maxHeartbeats 6200000
variable {A B X Y L M : Type}
  [Fintype A] [Fintype B] [Fintype X] [Fintype Y] [Fintype L] [Fintype M]
  [DecidableEq A] [DecidableEq B] [DecidableEq X] [DecidableEq Y] [DecidableEq L] [DecidableEq M]
  [Nonempty A] [Nonempty B]

def repeatedDeterministicDecay (win : X→Y→L→M→Prop) (q : X→Y→ℝ) : Prop :=
  ∃ c : ℝ,0<c ∧ ∃ N : ℕ,∀ j≥N,∀ f : (Fin j→X)→(Fin j→L),
    ∀ g : (Fin j→Y)→(Fin j→M),
      deterministicGameScore (allWinRepeated j win) (independentQuestions j q) f g≤Real.exp (-c*j)

/-- Actual unbounded equal dimensions and exact two-link nonmembership in D_k.
The only imported mathematical premise is the exponential classical bound
for the actual independent repeated games, the application of Raz. -/
theorem large_equal_dimensions_outside_Dk_given_Raz
    (m : ℕ) (R : Matrix (A×B) (A×B) ℂ) (rt : R.trace=1)
    (chain : ActivationComplexPPTChain m A B R)
    (win : X→Y→L→M→Prop) (q : X→Y→ℝ) (qm : ∑ x,∑ y,q x y=1) (q0 : ∀ x y,0≤q x y)
    (U : X→L→Matrix A A ℂ) (V : Y→M→Matrix B B ℂ)
    (u : ∀ x,POVM (U x)) (v : ∀ y,POVM (V y))
    (perf : ∀ x y a b,¬win x y a b→weight R (U x a) (V y b)=0)
    (D : ℕ) (D1 : 1<D) (da : Fintype.card A≤D) (db : Fintype.card B≤D)
    (raz : repeatedDeterministicDecay win q) :
    ∃ η : ℝ,0<η ∧ ∀ bound : ℕ,
      ∃ d≥bound,∃ (E F : Type) (_ : Fintype E) (_ : Fintype F) (_ : DecidableEq E) (_ : DecidableEq F)
        (_ : Nonempty E) (_ : Nonempty F),
      ∃ Z : Matrix (E×F) (E×F) ℂ, Fintype.card E=d ∧ Fintype.card F=d ∧ Z.trace=1 ∧
        ActivationComplexPPTChain m E F Z ∧ ¬SchmidtPartiallyTransposedCone ⌊(d:ℝ)^η⌋₊ Z := by
  classical
  obtain ⟨c,cp,N,dec⟩:=raz
  obtain ⟨η,hη,cut⟩:=parameterized_Raz_power_rank_cutoff (D:ℝ) (by exact_mod_cast D1) c cp
  refine ⟨η,hη,fun bound=>?_⟩
  let j := max (max N 1) bound
  have jp : 0<j := by dsimp [j]; omega
  have jN : N≤j := (le_max_left _ _).trans (le_max_left _ _)
  let d := D^j
  have dbound : bound≤d := by
    calc
      _ ≤ j := le_max_right _ _
      _ ≤ 2^j := (Nat.lt_two_pow_self (n:=j)).le
      _ ≤ _ := Nat.pow_le_pow_left (by omega) _
  let AA := Fin j→A
  let BB := Fin j→B
  let s := Real.exp (-c*j)
  let k := ⌊(d:ℝ)^η⌋₊
  let Ω := partyTensorPower (fun _ : Fin j=>R)
  let UU := repeatedPOVM j U
  let VV := repeatedPOVM j V
  let win' := allWinRepeated j win
  let q' := independentQuestions j q
  let W := winningObservable win' q' UU VV
  have ru x : POVM (UU x) := PPTActivationEncoding.assigned_tensor_povm _ (fun i=>u (x i))
  have rv y : POVM (VV y) := PPTActivationEncoding.assigned_tensor_povm _ (fun i=>v (y i))
  have pos x y : 0≤q' x y := Finset.prod_nonneg (fun i _=>q0 (x i) (y i))
  have pw : W.PosSemidef := winning_observable_pos _ _ pos _ _ ru rv
  have pt : (ptWord W).PosSemidef := transpose_winning_observable_pos _ _ pos _ _ ru rv
  have tr : Ω.trace=1 := by simp [Ω,partyTensorPower_trace,rt]
  have hperfect : (W*Ω).trace.re=1 := repeated_quantum_score_exactly_one win q qm U V u v R rt perf j
  have cap : ∀ f g, deterministicGameScore win' q' f g≤s := dec j jN
  have rankCut : (k:ℝ)*s<1 := by
    dsimp only [k,d]
    rw [Nat.cast_pow]
    exact cut j jp s le_rfl
  have excl : ¬SchmidtPartiallyTransposedCone k Ω :=
    excludes_Dk_with_perfect_score W pw pt s (Real.exp_pos _).le
      (winning_product_score_le_classical _ _ s _ _ ru rv cap)
      (transpose_winning_product_score_le_classical _ _ s _ _ ru rv cap) k rankCut Ω tr hperfect
  have ca : Fintype.card AA≤d := by
    dsimp only [AA,d]
    rw [Fintype.card_fun,Fintype.card_fin]
    exact Nat.pow_le_pow_left da _
  have cb : Fintype.card BB≤d := by
    dsimp only [BB,d]
    rw [Fintype.card_fun,Fintype.card_fin]
    exact Nat.pow_le_pow_left db _
  let E := AA⊕Fin (d-Fintype.card AA)
  let F := BB⊕Fin (d-Fintype.card BB)
  let Z : Matrix (E×F) (E×F) ℂ := sumPairPadding Ω
  have cardE : Fintype.card E=d := by
    dsimp only [E]
    rw [Fintype.card_sum,Fintype.card_fin]
    omega
  have cardF : Fintype.card F=d := by
    dsimp only [F]
    rw [Fintype.card_sum,Fintype.card_fin]
    omega
  refine ⟨d,dbound,E,F,inferInstance,inferInstance,inferInstance,inferInstance,
    inferInstance,inferInstance,Z,cardE,cardF,(PPTActivationEncoding.padding_trace _).trans tr,?_,?_⟩
  · exact padded_chain_same_length m Ω (activation_chain_tensor_same_length chain)
  · exact not_Dk_preserved_under_padding k Ω excl

#print axioms large_equal_dimensions_outside_Dk_given_Raz
end
end PPTActivationSchmidt
