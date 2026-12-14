import Suite.PPTActivationNoiseEndpoint
import Suite.PPTActivationRepresentedNormalize
import Suite.PPTActivationSchmidtRazEndpoint
namespace PPTActivationSchmidt
open LeanSuite.PPTSlot
open PPTActivationFiniteGame
open PPTActivationRepresented
open scoped Matrix Kronecker ComplexOrder BigOperators
noncomputable section
set_option maxHeartbeats 3500000
variable {A B D X Y L M : Type}
  [Fintype A] [Fintype B] [Fintype D] [Fintype X] [Fintype Y] [Fintype L] [Fintype M]
  [DecidableEq A] [DecidableEq B] [DecidableEq D] [DecidableEq X] [DecidableEq Y]
  [DecidableEq L] [DecidableEq M] [Nonempty A] [Nonempty B] [Nonempty L] [Nonempty M]

def deterministicClassicalValue (win : X→Y→L→M→Prop) (q : X→Y→ℝ) : ℝ :=
  sSup (Set.range (fun fg : (X→L)×(Y→M)=>deterministicGameScore win q fg.1 fg.2))

theorem deterministic_classical_value_le (win : X→Y→L→M→Prop) (q : X→Y→ℝ) (s : ℝ)
    (bound : ∀ f g,deterministicGameScore win q f g≤s) : deterministicClassicalValue win q≤s :=
  csSup_le (Set.range_nonempty _) (by
    intro x hx
    obtain ⟨fg,eq⟩ := hx
    rw [←eq]
    exact bound fg.1 fg.2)

/-- The source noise asymptotics with all matrix/Hilbert ingredients actual.
The exponential game bound and the represented-class protocol theorem are
the two explicit, logically independent external premises. -/
theorem original_powered_add_noise_given_external_theorems
    (F : Matrix (A×D) (A×D) ℂ) (G : Matrix (D×B) (D×B) ℂ)
    (f : PPTChoiPositive F) (g : PPTChoiPositive G)
    (R : Matrix (A×B) (A×B) ℂ) (rep : R=entryContract F G) (rt : R.trace=1)
    (win : X→Y→L→M→Prop) (q : X→Y→ℝ) (qm : ∑ x,∑ y,q x y=1) (q0 : ∀ x y,0≤q x y)
    (U : X→L→Matrix A A ℂ) (V : Y→M→Matrix B B ℂ)
    (u : ∀ x,POVM (U x)) (v : ∀ y,POVM (V y))
    (perf : ∀ x y a b,¬win x y a b→weight R (U x a) (V y b)=0)
    (raz : repeatedDeterministicDecay win q)
    (NoKey : (j : ℕ)→Matrix ((Fin j→A)×(Fin j→B)) ((Fin j→A)×(Fin j→B)) ℂ→Prop)
    (operational : ∀ j Z,Z.trace=1→LocalPPTUnitPureImage Z→NoKey j Z) :
    ∃ c : ℝ, 0<c ∧ ∃ N : ℕ, ∀ j≥N,
      let Ω := partyTensorPower (fun _ : Fin j=>R)
      let M₀ : Matrix ((Fin j→A)×(Fin j→B)) ((Fin j→A)×(Fin j→B)) ℂ := finiteMaximallyMixed
      let C := convexNoiseMix (Real.sqrt (Real.exp (-c*j))) Ω M₀
      let W := winningObservable (allWinRepeated j win) (independentQuestions j q) (repeatedPOVM j U) (repeatedPOVM j V)
      let s := deterministicClassicalValue (allWinRepeated j win) (independentQuestions j q)
      C.PosDef ∧ PPTChoiPositive C ∧ C.trace=1 ∧ NoKey j C ∧
      (∃ h : (C-M₀).IsHermitian,finiteHermitianTraceDistance C M₀ h≤Real.exp (-c*j/2)) ∧
      (0<s→Real.exp (c*j/2)≤(W*C).trace.re/s) := by
  obtain ⟨c,cp,N,raz⟩:=raz
  refine ⟨c,cp,max 1 N,?_⟩
  intro j jN
  dsimp only
  let s := Real.exp (-c*j)
  have s0 : 0<s := Real.exp_pos _
  have j0 : (0:ℝ)<j := by
    exact_mod_cast (lt_of_lt_of_le (by decide : 0<1) ((le_max_left 1 N).trans jN))
  have s1 : s<1 := by
    dsimp [s]
    rw [←Real.exp_zero,Real.exp_lt_exp]
    exact mul_neg_of_neg_of_pos (neg_neg_of_pos cp) j0
  have r := raz j ((le_max_right 1 N).trans jN)
  have ss := original_two_link_powered_noise_snapshot F G f g R rep rt win q qm q0 U V u v perf j s s0 s1 r
  dsimp only at ss
  obtain ⟨tr,rank,pt,repr,⟨h,dist⟩,score,ratio⟩ := ss
  have bound := sqrt_Raz_noise_rates c cp j s s0 le_rfl
  refine ⟨rank,pt,tr,operational j _ tr (local_PPT_pure_image_can_normalize _ repr tr),
    ⟨h,dist.trans bound.1⟩,?_⟩
  intro v0
  apply bound.2.trans (ratio.trans _)
  have cv := deterministic_classical_value_le _ _ s r
  exact div_le_div_of_nonneg_left ((Real.sqrt_nonneg s).trans score) v0 cv

#print axioms original_powered_add_noise_given_external_theorems
end
end PPTActivationSchmidt
