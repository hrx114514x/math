import Suite.PPTV15RationalMarkedSpace
import Suite.PPTV15PaddedAgreement

namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators
noncomputable section

section generic
variable {D : Type} [Fintype D] [DecidableEq D]

theorem rational_column_span_bot : RationalColumnSpan (⊥ : Submodule ℂ (D→ℂ)) := by
  refine ⟨0,0,fun v => ?_⟩
  constructor
  · intro h
    refine ⟨0,?_⟩
    have e : v=0 := h
    rw [e,Matrix.mulVec_zero]
  · rintro ⟨w,rfl⟩
    have hw : w=0 := by ext i; exact Fin.elim0 i
    rw [hw,Matrix.mulVec_zero]
    exact Submodule.zero_mem _

theorem rational_column_span_sup (U V : Submodule ℂ (D→ℂ))
    (hU : RationalColumnSpan U) (hV : RationalColumnSpan V) :
    RationalColumnSpan (U⊔V) := by
  obtain ⟨n,E,hE⟩ := hU
  obtain ⟨m,F,hF⟩ := hV
  let G : Matrix D (Fin n ⊕ Fin m) ℚ := fun i j => Sum.elim (E i) (F i) j
  obtain ⟨k,B,_,hB⟩ := rational_span_select_basis G
  refine ⟨k,B,fun v => ?_⟩
  rw [← hB v]
  have e (c : (Fin n⊕Fin m)→ℂ) :
      cplxRatBasis G*ᵥc=(cplxRatBasis E*ᵥ(fun i => c (Sum.inl i)))+
        (cplxRatBasis F*ᵥ(fun i => c (Sum.inr i))) := by
    ext i
    simp only [Matrix.mulVec,dotProduct,cplxRatBasis,Matrix.map_apply,Pi.add_apply,
      Fintype.sum_sum_type,G,Sum.elim_inl,Sum.elim_inr]
  constructor
  · intro h
    obtain ⟨u,hu,w,hw,eq⟩ := Submodule.mem_sup.mp h
    obtain ⟨a,ha⟩ := (hE _).mp hu
    obtain ⟨b,hb⟩ := (hF _).mp hw
    refine ⟨Sum.elim a b,?_⟩
    rw [e]
    simpa only [Sum.elim_inl,Sum.elim_inr,ha,hb] using eq
  · rintro ⟨c,rfl⟩
    rw [e]
    exact Submodule.add_mem_sup ((hE _).mpr ⟨_,rfl⟩) ((hF _).mpr ⟨_,rfl⟩)

theorem rational_span_projector_columns (U : Submodule ℂ (D→ℂ)) (hU : RationalColumnSpan U) :
    ∃ P : Matrix D D ℚ, Submodule.span ℂ (Set.range (fun i d => (P d i:ℂ)))=U := by
  obtain ⟨P,_,hPi,hP⟩ := rational_span_exact_projector U hU
  refine ⟨P,?_⟩
  ext v
  rw [Submodule.mem_span_range_iff_exists_fun,hP]
  have e (w : D→ℂ) : (∑ i,w i•(fun d => (P d i:ℂ)))=cplxRat P*ᵥw := by
    ext i
    simp [Matrix.mulVec,dotProduct,cplxRat,mul_comm]
  constructor
  · rintro ⟨w,rfl⟩
    rw [e,Matrix.mulVec_mulVec,hPi]
  · intro h
    exact ⟨v,(e v).trans h⟩
end generic

variable {Q R F A : Type} [Fintype Q] [Fintype R] [Fintype F] [Fintype A]
variable [DecidableEq Q] [DecidableEq R] [DecidableEq F] [DecidableEq A] [Nonempty F]
local notation "D" => (R→A)
local notation "L₀" => (R×R×F×F)
local notation "L" => Q×L₀

theorem rational_full_label_space (α : A→ℂ) (ar : ∀ i, CoeffRat (α i)) (S : Q→Finset R)
    (U : Q→R→F→Submodule ℂ (A→ℂ)) (hU : ∀ q r j, RationalColumnSpan (U q r j)) (p : L) :
    RationalColumnSpan (fullTestSpace α S U p) := by
  unfold fullTestSpace
  split_ifs
  · exact rational_column_span_sup _ _
      (rational_fullMarkedSpace α ar _ _ (hU _ _ _))
      (rational_fullMarkedSpace α ar _ _ (hU _ _ _))
  · exact rational_column_span_bot

/-- No supplied rational overlap basis is needed once the original
old slot spaces are rational. Both label bases and overlap
spanning columns are now chosen internally. -/
theorem rational_label_and_overlap_choices (α : A→ℂ) (ar : ∀ i, CoeffRat (α i))
    (S : Q→Finset R) (J : Q→R→Finset F)
    (U : Q→R→F→Submodule ℂ (A→ℂ)) (hU : ∀ q r j, RationalColumnSpan (U q r j)) :
    (∀ p : L, ∃ n : ℕ, ∃ E : Matrix D (Fin n) ℚ,
      Function.Injective (fun w : Fin n→ℚ => E*ᵥw) ∧
      ∀ v∈fullTestSpace α S U p, ∃ c : Fin n→ℂ, cplxRatBasis E*ᵥc=v) ∧
    ∃ b : Q→L₀→L₀→D→D→ℚ, ∀ q p p',
      Submodule.span ℂ (Set.range (fun i d => (b q p p' i d:ℂ))) =
        restrictLabelSpaces J (fullTestSpace α S U) (q,p) ⊓
        restrictLabelSpaces J (fullTestSpace α S U) (q,p') := by
  classical
  have hK := rational_full_label_space α ar S U hU
  refine ⟨?_,?_⟩
  · intro p
    obtain ⟨n,E,e⟩ := hK p
    obtain ⟨d,B,hi,hB⟩ := rational_span_select_basis E
    exact ⟨d,B,hi,fun v hv => (hB v).mp ((e v).mp hv)⟩
  · have hh (p : L) : RationalColumnSpan (restrictLabelSpaces J (fullTestSpace α S U) p) := by
      unfold restrictLabelSpaces
      split_ifs
      · exact hK p
      · exact rational_column_span_bot
    have E (q : Q) (p p' : L₀) : ∃ R₀ : Matrix D D ℚ,
        Submodule.span ℂ (Set.range (fun i d => (R₀ d i:ℂ))) =
          restrictLabelSpaces J (fullTestSpace α S U) (q,p) ⊓
          restrictLabelSpaces J (fullTestSpace α S U) (q,p') :=
        rational_span_projector_columns _ (rational_column_span_inf _ _ (hh (q,p)) (hh (q,p')))
    choose R₀ h using E
    exact ⟨fun q p p' i d => R₀ q p p' d i,h⟩

#print axioms rational_label_and_overlap_choices
end
end LeanSuite.PPTSlot
