import Suite.PPTV15CompletionSandwichClean
import Suite.PPTV15MarkedBlockDecay
import Suite.PPTV15OrdinaryTypeTraceClean
import Suite.PPTV15TotalTraceSupport

namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators ComplexOrder Kronecker
noncomputable section
variable {Q R F A B : Type} [Fintype Q] [Fintype R] [Fintype F] [Fintype A] [Fintype B]
variable [DecidableEq Q] [DecidableEq R] [DecidableEq F] [DecidableEq A] [DecidableEq B] [Nonempty F]
local notation "D" => R→A
local notation "H" => R×R×F×F
local notation "L" => Q×H
local notation "M" => Matrix (L×D) (L×D) ℂ

/-- The marked-pair estimate for every actual diagonal label, with
one common constant and the very same finite variable-label completion. -/
theorem actual_completion_ordinary_decay_clean (α : A→ℂ) (S : Q→Finset R)
    (U : F→Submodule ℂ (A→ℂ)) (u : Q→R→F→A→ℂ) (hu : ∀ q r i, u q r i∈U i)
    (J : Q→R→Finset F) (hz : ∀ q r i, i∉J q r → u q r i=0)
    (pick : ∀ q q', q≠q' → ChosenSlots S q q')
    (PA : F→Matrix A A ℂ) (PB : F→Matrix B B ℂ)
    (hPA : ∀ i, (PA i).IsHermitian) (hPAi : ∀ i, PA i*PA i=PA i)
    (hPB : ∀ i, (PB i).IsHermitian) (hPBi : ∀ i, PB i*PB i=PB i)
    (hfix : ∀ i x, x∈U i → PA i*ᵥx=x)
    (P : L→Matrix D D ℂ) (hP : ∀ i, (P i).IsHermitian) (hPi : ∀ i, P i*P i=P i)
    (hPf : ∀ p v, v∈fullTestSpace α S (fun _ _ i => U i) p → P p*ᵥv=v)
    (hPc : ∀ p d, (fun i => P p i d)∈fullTestSpace α S (fun _ _ i => U i) p)
    (b : Q→H→H→D→D→ℂ)
    (hb : ∀ q a a' i, b q a a' i∈restrictLabelSpaces J (fullTestSpace α S (fun _ _ j => U j)) (q,a) ⊓
      restrictLabelSpaces J (fullTestSpace α S (fun _ _ j => U j)) (q,a'))
    (m : ℝ→ℂ) (X : ℝ→Matrix (A×B) (A×B) ℂ)
    (ε C₀ C₁ K : ℝ) (hC₀ : 0≤C₀) (hC₁ : 0≤C₁) (hK : 0≤K) (N : ℕ)
    (hX : ∀ t, 0<t → t≤ε → (X t).PosSemidef)
    (hα : ∀ t, 0<t → t≤ε → LeanSuite.GlueV10.form (bobMarginal (X t)) α α=1)
    (htr : ∀ t, 0<t → t≤ε → (X t).trace.re≤C₁/t)
    (hpair : ∀ t, 0<t → t≤ε → ∀ i, ((PA i ⊗ₖ PB i)*X t).trace.re≤C₀*t^N) :
    let C (t : ℝ) := symmetricPart (assembleC1 α S u pick)+
      ((t^3:ℝ):ℂ)•labelProjector (restrictLocalProjectors J P)+(m t)•realGroupedC0 b
    (∀ t, 0<t → t≤ε → (C t).PosSemidef ∧ EntryReal (C t) ∧ entryMass (C t)≤K/t^3) →
    ∃ E : ℝ, 0≤E ∧ ∀ t, 0<t → t≤ε → ∀ p : L,
      ((ordinaryBobProjector PB p.2)*contractLocal (diagonalLabelBlock (C t) p)
        (partyTensorPower fun _ : R => X t)).trace.re≤E*(t^N/t^4) := by
  classical
  dsimp only
  intro hc
  let Pr := restrictLocalProjectors J P
  let UU : Q→R→F→Submodule ℂ (A→ℂ) := fun _ _ j => U j
  let C (t : ℝ) : M := symmetricPart (assembleC1 α S u pick)+
      ((t^3:ℝ):ℂ)•labelProjector Pr+(m t)•realGroupedC0 b
  have hr (p : L) : (Pr p).IsHermitian := by
    by_cases h : allowedMarkLabel J p <;> simp [Pr,restrictLocalProjectors,h,hP]
  have hi (p : L) : Pr p*Pr p=Pr p := by
    by_cases h : allowedMarkLabel J p <;> simp [Pr,restrictLocalProjectors,h,hPi]
  have hrc (p : L) (d : D) : (fun j => Pr p j d)∈fullTestSpace α S UU p := by
    by_cases h : allowedMarkLabel J p
    · simpa [Pr,restrictLocalProjectors,h] using hPc p d
    · rw [show Pr p=0 by simp [Pr,restrictLocalProjectors,h]]
      change (0:D→ℂ)∈_
      exact Submodule.zero_mem _
  have e (p : L) : ∃ E : ℝ, 0≤E ∧ ∀ t, 0<t → t≤ε →
      ((ordinaryBobProjector PB p.2)*contractLocal (diagonalLabelBlock (C t) p)
        (partyTensorPower fun _ : R => X t)).trace.re≤E*(t^N/t^4) := by
    by_cases h : p.2.1=p.2.2.1
    · refine ⟨0,le_rfl,fun t _ _ => ?_⟩
      simp [ordinaryBobProjector,h]
    · apply actual_full_label_ordinary_decay α S U p h PA PB hPA hPAi hPB hPBi hfix
        (Pr p) (hr p) (hi p) (hrc p) X (fun t => diagonalLabelBlock (C t) p)
        ε C₀ C₁ K hC₀ hC₁ hK N hX hα htr hpair
      intro t ht hte
      obtain ⟨hp,hreal,hnorm⟩ := hc t ht hte
      have hSand : labelProjector Pr*C t*labelProjector Pr=C t :=
        actual_completion_restricted_sandwich_clean α S u UU hu J hz pick P hP hPi hPf b hb _ _
      exact ⟨block_hermitian _ hp.isHermitian p,block_transpose_real _ hp.isHermitian hreal p,
        support_diagonal_from_global _ Pr hr hSand p,(entryMass_diagonalBlock _ p).trans hnorm⟩
  choose E hE hBE using e
  refine ⟨∑ p,E p,Finset.sum_nonneg (fun p _ => hE p),fun t ht hte p => (hBE p t ht hte).trans ?_⟩
  exact mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (fun i _ => hE i) (Finset.mem_univ p)) (by positivity)

#print axioms actual_completion_ordinary_decay_clean
end
end LeanSuite.PPTSlot
