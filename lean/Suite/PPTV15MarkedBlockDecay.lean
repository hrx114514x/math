import Suite.PPTV15OrdinaryMarkedWords
import Suite.PPTV15ActualOrdinaryDecay
import Suite.PPTV15ActualAnchorRestore

namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators ComplexOrder Kronecker
noncomputable section
variable {Q R F A B : Type} [Fintype Q] [Fintype R] [Fintype F] [Fintype A] [Fintype B]
variable [DecidableEq Q] [DecidableEq R] [DecidableEq F] [DecidableEq A] [DecidableEq B] [Nonempty F]
local notation "D" => R→A
local notation "H" => R×R×F×F
local notation "L" => Q×H

/-- Ordinary pair decay on the actual full label space, with its
original marked projectors rather than an assumed word certificate. -/
theorem actual_full_label_ordinary_decay (α : A→ℂ) (S : Q→Finset R)
    (U : F→Submodule ℂ (A→ℂ)) (p : L) (hn : p.2.1≠p.2.2.1)
    (PA : F→Matrix A A ℂ) (PB : F→Matrix B B ℂ)
    (hPA : ∀ i, (PA i).IsHermitian) (hPAi : ∀ i, PA i*PA i=PA i)
    (hPB : ∀ i, (PB i).IsHermitian) (hPBi : ∀ i, PB i*PB i=PB i)
    (hfix : ∀ i x, x∈U i → PA i*ᵥx=x)
    (P : Matrix D D ℂ) (hP : P.IsHermitian) (hPi : P*P=P)
    (hPc : ∀ d, (fun i => P i d)∈fullTestSpace α S (fun _ _ i => U i) p)
    (X : ℝ→Matrix (A×B) (A×B) ℂ) (Cdiag : ℝ→Matrix D D ℂ)
    (ε C₀ C₁ K : ℝ) (hC₀ : 0≤C₀) (hC₁ : 0≤C₁) (hK : 0≤K) (N : ℕ)
    (hX : ∀ t, 0<t → t≤ε → (X t).PosSemidef)
    (hα : ∀ t, 0<t → t≤ε → LeanSuite.GlueV10.form (bobMarginal (X t)) α α=1)
    (htr : ∀ t, 0<t → t≤ε → (X t).trace.re≤C₁/t)
    (hpair : ∀ t, 0<t → t≤ε → ∀ i, ((PA i ⊗ₖ PB i)*X t).trace.re≤C₀*t^N)
    (hA : ∀ t, 0<t → t≤ε → (Cdiag t).IsHermitian ∧ (Cdiag t)ᵀ=Cdiag t ∧
      P*Cdiag t*P=Cdiag t ∧ entryMass (Cdiag t)≤K/t^3) :
    ∃ E : ℝ, 0≤E ∧ ∀ t, 0<t → t≤ε →
      ((ordinaryBobProjector PB p.2)*contractLocal (Cdiag t) (partyTensorPower fun _ : R => X t)).trace.re
        ≤ E*(t^N/t^4) := by
  classical
  let UU : Q→R→F→Submodule ℂ (A→ℂ) := fun _ _ i => U i
  let I := Fin (Module.finrank ℂ (Submodule.span ℂ (ordinaryMarkedWords α UU p)))
  obtain ⟨f,hf,hspan⟩ := ordinary_marked_finite_generator α UU p
  change I→(D→ℂ) at f
  have hh (j : I) := hf j
  unfold ordinaryMarkedWords at hh
  simp only [Set.mem_setOf_eq] at hh
  choose flag g other h using hh
  let r (j : I) := if flag j then p.2.1 else p.2.2.1
  let mark (j : I) := if flag j then p.2.2.2.1 else p.2.2.2.2
  let QB := ordinaryBobShape PB p.2
  have rQ (j : I) : QB (r j)=PB (mark j) := by
    cases hj : flag j <;> simp [QB,r,mark,hj,ordinaryBobShape,Function.update_of_ne hn]
  have QBH (j : R) : (QB j).IsHermitian := by
    by_cases h1 : j=p.2.1
    · subst j; simpa [QB,ordinaryBobShape,Function.update_of_ne hn] using hPB p.2.2.2.1
    · by_cases h2 : j=p.2.2.1
      · subst j; simpa [QB,ordinaryBobShape] using hPB p.2.2.2.2
      · simp [QB,ordinaryBobShape,Function.update_of_ne h1,Function.update_of_ne h2]
  have QBI (j : R) : QB j*QB j=QB j := by
    by_cases h1 : j=p.2.1
    · subst j; simpa [QB,ordinaryBobShape,Function.update_of_ne hn] using hPBi p.2.2.2.1
    · by_cases h2 : j=p.2.2.1
      · subst j; simpa [QB,ordinaryBobShape] using hPBi p.2.2.2.2
      · simp [QB,ordinaryBobShape,Function.update_of_ne h1,Function.update_of_ne h2]
  have hcc (d : D) : ∃ c : I→ℂ, ∑ j,c j•f j=(fun i => P i d) :=
    hspan _ (fullTestSpace_le_ordinaryMarkedWords α S UU p (hPc d))
  choose c hc using hcc
  have hcg (d : D) : (fun i => P i d)=∑ j,c d j•tensorProductVec (g j) := by
    rw [← hc]
    exact Finset.sum_congr rfl (fun j _ => congrArg (fun v : D→ℂ => c d j•v) (h j).2.2.2)
  have old (t : ℝ) (ht : 0<t) (hte : t≤ε) (j : I) :
      ((PA (mark j) ⊗ₖ QB (r j))*X t).trace.re≤C₀*t^N := by
    rw [rQ]
    exact hpair t ht hte (mark j)
  have hB := actual_ordinary_pair_decay α g r other (fun i => (h i).1)
    (fun i => (h i).2.2.1) P hP hPi QB QBH QBI (fun j => PA (mark j))
    (fun j => hPA (mark j)) (fun j => hPAi (mark j))
    (fun j => hfix (mark j) _ (h j).2.1) c hcg X Cdiag ε C₀ C₁ K hC₀ hC₁ hK N
    hX hα htr old hA
  simpa [ordinaryBobProjector,hn,QB] using hB

#print axioms actual_full_label_ordinary_decay
end
end LeanSuite.PPTSlot
