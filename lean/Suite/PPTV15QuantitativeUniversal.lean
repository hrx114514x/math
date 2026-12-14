import Suite.PPTV15QuantitativeTestTransition
import Suite.PPTV15OrdinaryDifferenceTrace

namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators ComplexOrder Kronecker
noncomputable section
variable {A B R F : Type} [Fintype A] [Fintype B] [Fintype R] [Fintype F]
variable [DecidableEq A] [DecidableEq B] [DecidableEq R] [DecidableEq F] [Nonempty F]
local notation "H" => R×R×F×F
local notation "D" => (R→A)
local notation "Y" => (R→B)
local notation "form" => LeanSuite.GlueV10.form

/-- The literal universal tests of §§2–5, including exact omission
of invalid ordinary labels. Empty sets in unchosen slots are padded
internally; this does not alter any eligible label. -/
theorem actual_quantitative_universal_transition (a : A→ℚ) (ha : (fun i => (a i:ℂ))≠0)
    (U : F→Submodule ℂ (A→ℂ)) (hU : ∀ i, RationalColumnSpan (U i))
    (PA : F→Matrix A A ℂ) (PB : F→Matrix B B ℂ)
    (hPA : ∀ i, (PA i).IsHermitian) (hPAi : ∀ i, PA i*PA i=PA i)
    (hPB : ∀ i, (PB i).IsHermitian) (hPBi : ∀ i, PB i*PB i=PB i)
    (hfixOld : ∀ i x, x∈U i → PA i*ᵥx=x)
    (C₀ : ℝ) (hC₀ : 0≤C₀) (N : ℕ)
    (X : ℝ→Matrix (A×B) (A×B) ℂ) (δ T : ℝ) (hδ : 0<δ) (hT : 0≤T)
    (hX : ∀ t, 0<t → t≤δ → (X t).PosSemidef)
    (hPT : ∀ t, 0<t → t≤δ → ptWord (X t)=X t)
    (hRat : ∀ t : ℚ, 0<(t:ℝ) → (t:ℝ)≤δ → EntryRat (X (t:ℝ)))
    (hpair : ∀ t, 0<t → t≤δ → ∀ i, ((PA i ⊗ₖ PB i)*X t).trace.re≤C₀*t^N)
    (htr : ∀ t, 0<t → t≤δ → (X t).trace.re≤T/t)
    (hα : ∀ t, 0<t → t≤δ → form (bobMarginal (X t)) (fun d => (a d:ℂ)) (fun d => (a d:ℂ))=1) :
    let α : A→ℂ := fun d => (a d:ℂ)
    let Q := AllTests (R:=R) α U
    let L := Q×H
    ∃ Jc : ℚ→Matrix (L×D) (L×D) ℂ, ∃ ε C K E : ℝ, 0<ε ∧ 0≤C ∧ 0≤K ∧ 0≤E ∧
      ∀ t : ℚ, 0<(t:ℝ) → (t:ℝ)≤ε →
        let Ct := Jc t
        let Z := entryContract Ct (partyTensorPower fun _ : R => X (t:ℝ))
        Ct.PosSemidef ∧ ptWord Ct=Ct ∧ ptLabel Ct=Ct ∧ EntryRat Ct ∧
        Z.PosSemidef ∧ ptWord Z=Z ∧ ptLabel Z=Z ∧ EntryRat Z ∧
        (∀ i j : L×Y, (¬validOrdinaryLabel α U i.1.1 i.1.2 ∨ ¬validOrdinaryLabel α U j.1.1 j.1.2) → Z i j=0) ∧
        (∀ h : H, ((ordinaryTypeProjector α U h ⊗ₖ ordinaryBobProjector PB h)*Z).trace.re
          ≤E*((t:ℝ)^N/(t:ℝ)^4)) ∧
        Z.trace.re≤C/(t:ℝ)^5 ∧
        (∀ q, |(form (bobMarginal Z) (ordinaryAnchor α U q) (ordinaryAnchor α U q)).re-1|≤K*(t:ℝ)) ∧
        (∀ q q', q≠q' →
          (collapseTest Z q q+collapseTest Z q' q'-collapseTest Z q q'-collapseTest Z q' q).trace.re ≤
            2*K*(t:ℝ)) := by
  classical
  dsimp only
  let α : A→ℂ := fun d => (a d:ℂ)
  let Q := AllTests (R:=R) α U
  let L := Q×H
  let S (q : Q) := q.val.1
  let J (q : Q) (r : R) := if (q.val.2 r).Nonempty then q.val.2 r else Finset.univ
  have non (q : Q) (r : R) (hr : r∈S q) : (q.val.2 r).Nonempty := by
    by_contra nh
    have eq : q.val.2 r=∅ := Finset.not_nonempty_iff_eq_empty.mp nh
    have ar := q.property.2 r hr
    rw [eq] at ar
    have az : α=0 := by simpa using ar
    exact ha az
  have Jq (q : Q) (r : R) (hr : r∈S q) : J q r=q.val.2 r := if_pos (non q r hr)
  have hJ (q : Q) (r : R) : (J q r).Nonempty := by
    by_cases h : (q.val.2 r).Nonempty <;> simpa [J,h] using h
  have same (p : L) : validTestLabel S J p ↔ validOrdinaryLabel α U p.1 p.2 := by
    constructor
    · rintro ⟨⟨h1,h2,h3⟩,h4,h5⟩
      exact ⟨h1,h2,h3,Jq _ _ h1 ▸ h4,Jq _ _ h2 ▸ h5⟩
    · rintro ⟨h1,h2,h3,h4,h5⟩
      exact ⟨⟨h1,h2,h3⟩,by
        change _∈J _ _ ∧ _∈J _ _
        rw [Jq _ _ h1,Jq _ _ h2]
        exact ⟨h4,h5⟩⟩
  obtain ⟨u,_,pick,P,C0,M₀,_,ε,hε,k,g,hk,hg,hC⟩ := actual_quantitative_test_transition_from_cover a S J U hU
    (fun q => q.property.1) hJ (fun q r h => by rw [Jq q r h]; exact q.property.2 r h)
    PA PB hPA hPAi hPB hPBi hfixOld C₀ hC₀ N X δ T hδ hT hX hPT hRat hpair htr hα
  let C1 := symmetricPart (assembleC1 α S u pick)
  let Jc (t : ℚ) := C1+(((t:ℝ)^3:ℝ):ℂ)•P+(((M₀:ℝ)/(t:ℝ)^3:ℝ):ℂ)•C0
  let C := (Fintype.card L:ℝ)*(entryMass C1+entryMass P+(M₀:ℝ)*entryMass C0)*k
  let K := (Fintype.card H:ℝ)*k
  have hC0 : 0≤C := mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (add_nonneg
    (add_nonneg (entryMass_nonneg _) (entryMass_nonneg _))
    (mul_nonneg (Nat.cast_nonneg _) (entryMass_nonneg _)))) hk
  let E := (Fintype.card Q:ℝ)*g
  refine ⟨Jc,ε,C,K,E,hε,hC0,mul_nonneg (Nat.cast_nonneg _) hk,
    mul_nonneg (Nat.cast_nonneg _) hg,fun t ht hte => ?_⟩
  obtain ⟨p,w,l,_,_,⟨CQ,hq⟩,z,zW,zL,zRat,zsupp,zord,ztrace,znear,zdiff⟩ := hC t ht hte
  let Z := entryContract (Jc t) (partyTensorPower fun _ : R => X (t:ℝ))
  have zsu (i j : L×Y)
      (h : ¬validOrdinaryLabel α U i.1.1 i.1.2 ∨ ¬validOrdinaryLabel α U j.1.1 j.1.2) : Z i j=0 :=
    zsupp i j (h.imp (fun h e => h ((same _).mp e)) (fun h e => h ((same _).mp e)))
  refine ⟨p,w,l,?_,z,zW,zL,zRat,zsu,?_,ztrace,?_,zdiff⟩
  · change EntryRat (Jc t)
    rw [← show cplxRat CQ=Jc t from hq]
    exact cplxRat_entryRat _
  · intro h
    change ((ordinaryTypeProjector α U h ⊗ₖ ordinaryBobProjector PB h)*Z).trace.re≤_
    rw [show Z=entryContract (Jc t) (partyTensorPower fun _ : R => X (t:ℝ)) from rfl,
      ordinaryType_projection_trace,Complex.re_sum]
    calc
      _ ≤ ∑ q : Q, g*((t:ℝ)^N/(t:ℝ)^4) := by
        apply Finset.sum_le_sum
        intro q _
        split_ifs
        · exact zord (q,h)
        · simp
          positivity
      _ = _ := by simp [E]; ring
  · intro q
    change |(form (bobMarginal Z) (ordinaryAnchor α U q) (ordinaryAnchor α U q)).re-1|≤_
    rw [actual_ordinary_anchor_marginal α U Z zsu]
    exact znear q

#print axioms actual_quantitative_universal_transition
end
end LeanSuite.PPTSlot
