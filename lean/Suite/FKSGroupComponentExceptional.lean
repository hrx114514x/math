import Suite.FKSGroupComponentSix

namespace FKS
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 0
set_option linter.unusedSectionVars false
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]
variable {edges : E → Finset V} {h : E → ℝ} {s t a b : Finset E}

def rankList222 (edges : E → Finset V) (side : Finset E) : Prop :=
  ∀ e ∈ side, (edges e).card = 2

def rankList223 (edges : E → Finset V) (side : Finset E) : Prop :=
  ∃ g ∈ side, (edges g).card = 3 ∧ ∀ e ∈ side, e ≠ g → (edges e).card = 2

theorem rankList223_rank_le (edges : E → Finset V) (side : Finset E)
    (H : rankList223 edges side) : ∀ e ∈ side, (edges e).card ≤ 3 := by
  obtain ⟨g,hg,h3,H⟩ := H
  intro e he
  by_cases J : e=g
  · simpa [J,h3]
  · simpa [H e he J]

/-- Remaining 3×3 input from the explicit rank-list accounting. A weak
saving only needs the upper ranks, while all-rejected cases need both
positive six-charge flags for the checked exceptions. -/
structure TripleDeficitClassification (edges : E → Finset V) (side : Finset E)
    (rho : ℝ) (positiveSix : Prop) : Prop where
  small : sidePenaltyDeficit edges side rho < 1/400 →
    rankList222 edges side ∨ (rankList223 edges side ∧ positiveSix)
  negative : sidePenaltyDeficit edges side rho < 0 →
    rankList223 edges side ∧ positiveSix

def componentAllRejected (L : BlockerAssignment edges h s) (R : BlockerAssignment edges h t)
    (a b : Finset E) : Prop :=
  (∀ e ∈ a, h (R.pivot e) < 2*loss edges t h e) ∧
  (∀ e ∈ b, h (L.pivot e) < 2*loss edges s h e)

/-- Turn the exact exceptional cover-list information and the two
checked six-leaf exclusions into the scalar comparison certificate. -/
theorem three_side_certificate_of_classifications
    (L : BlockerAssignment edges h s) (R : BlockerAssignment edges h t)
    (PA : TripleDeficitClassification edges a rhoA sixA)
    (PB : TripleDeficitClassification edges b rhoB sixB)
    (hab : componentAllRejected L R a b →
      rankList223 edges a → sixA → rankList222 edges b → False)
    (hba : componentAllRejected L R a b →
      rankList222 edges a → rankList223 edges b → sixB → False)
    (hboth : rankList223 edges a → sixA → rankList223 edges b → sixB → False) :
    ThreeSideCertificate L R a b rhoA rhoB := by
  classical
  by_cases H : 0 ≤ sidePenaltyDeficit edges a rhoA ∧ 0 ≤ sidePenaltyDeficit edges b rhoB
  · exact Or.inl H
  by_cases HA : 1/400 ≤ sidePenaltyDeficit edges a rhoA
  · exact Or.inr (Or.inl (Or.inl HA))
  by_cases HB : 1/400 ≤ sidePenaltyDeficit edges b rhoB
  · exact Or.inr (Or.inl (Or.inr HB))
  have HA' := PA.small (lt_of_not_ge HA)
  have HB' := PB.small (lt_of_not_ge HB)
  have Hra : ∀ e ∈ a, (edges e).card ≤ 3 := by
    rcases HA' with H | ⟨H,_⟩
    · intro e he; rw [H e he]; decide
    · exact rankList223_rank_le edges a H
  have Hrb : ∀ e ∈ b, (edges e).card ≤ 3 := by
    rcases HB' with H | ⟨H,_⟩
    · intro e he; rw [H e he]; decide
    · exact rankList223_rank_le edges b H
  by_cases HAr : ∀ e ∈ a, h (R.pivot e) < 2*loss edges t h e
  · by_cases HBr : ∀ e ∈ b, h (L.pivot e) < 2*loss edges s h e
    · exfalso
      have Hreject : componentAllRejected L R a b := ⟨HAr,HBr⟩
      push_neg at H
      by_cases Hneg : sidePenaltyDeficit edges a rhoA < 0
      · obtain ⟨h223A,h6A⟩ := PA.negative Hneg
        rcases HB' with h222B|⟨h223B,h6B⟩
        · exact hab Hreject h223A h6A h222B
        · exact hboth h223A h6A h223B h6B
      · have hBneg : sidePenaltyDeficit edges b rhoB < 0 := H (le_of_not_gt Hneg)
        obtain ⟨h223B,h6B⟩ := PB.negative hBneg
        rcases HA' with h222A|⟨h223A,h6A⟩
        · exact hba Hreject h222A h223B h6B
        · exact hboth h223A h6A h223B h6B
    · push_neg at HBr
      obtain ⟨e,he,hew⟩ := HBr
      exact Or.inr (Or.inr (Or.inr ⟨e,he,Hrb e he,hew⟩))
  · push_neg at HAr
    obtain ⟨e,he,hew⟩ := HAr
    exact Or.inr (Or.inr (Or.inl ⟨e,he,Hra e he,hew⟩))

#print axioms three_side_certificate_of_classifications
end
end FKS
