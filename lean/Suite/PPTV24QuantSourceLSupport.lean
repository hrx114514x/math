import Suite.PPTV24QuantSourceArraySupport
import Suite.PPTV24QuantSourceRealWords
namespace LeanSuite.PPTSlot
open Set
open scoped Matrix BigOperators Kronecker ComplexOrder
noncomputable section
set_option maxHeartbeats 2000000
variable {A P : Type} {k s : ℕ} [Fintype A] [Fintype P]
local notation "L" => QuantNewLabel P k s
local notation "D" => (QuantSlot k→A)

theorem quant_source_single_carries_span (x : A→ℂ) (u : P→Fin s→A→ℂ)
    (l : L) (w : QuantSourceChoice P k s) (h : quantSourceCarries l w) :
    quantSourceSingleVec x u w∈quantSourceMarker u l :=
  quant_marked_carries_word u l w h _ (quant_choice_word_marks_given_occurrence x u w.1 w.2)

theorem quant_source_double_carries_span (x : A→ℂ) (u : P→Fin s→A→ℂ)
    (l : L) (w z : QuantSourceChoice P k s) (ne : w.2.1≠z.2.1)
    (h : quantSourceCarries l w ∨ quantSourceCarries l z) :
    quantSourceDoubleVec x u w z∈quantSourceMarker u l := by
  have hz := quant_double_word_marks_both_occurrences x u w.1 z.1 w.2 z.2 ne
  rcases h with h|h
  · exact quant_marked_carries_word u l w h _ hz.1
  · exact quant_marked_carries_word u l z h _ hz.2

theorem quant_source_kronecker_dyad_label_row (S : Submodule ℂ (D→ℂ)) (l : L)
    (A₀ : Matrix L L ℂ) (v w : D→ℂ)
    (vr : ∀ d,star (v d)=v d) (wr : ∀ d,star (w d)=w d)
    (h : ∀ r,A₀ r l≠0 → v∈S ∧ w∈S) :
    isSupportedAtLabel S l (A₀⊗ₖsymmetricOuter v w) := by
  intro q
  let c := A₀ q.1 l*(1/2:ℂ)
  have eq : (fun d=>(A₀⊗ₖsymmetricOuter v w) q (l,d))=
      (c*v q.2) • w + (c*w q.2) • v := by
    funext d
    simp only [Matrix.kronecker_apply,Matrix.kroneckerMap_apply,symmetricOuter,Matrix.smul_apply,smul_eq_mul,Matrix.add_apply,pairOuter,
      vr,wr,Pi.add_apply,Pi.smul_apply,c]
    ring
  rw [eq]
  by_cases h0 : A₀ q.1 l=0
  · simp [c,h0]
  · exact S.add_mem (S.smul_mem _ (h _ h0).2) (S.smul_mem _ (h _ h0).1)

theorem quant_source_L_marked_support (x : A→ℂ) (u : P→Fin s→A→ℂ)
    (order : QuantTestAssignment P k→ℕ)
    (xr : ∀ a,star (x a)=x a) (ur : ∀ p i a,star (u p i a)=u p i a) (l : L) :
    isSupportedAtLabel (quantSourceMarker u l) l (quantSourceL x u order) := by
  classical
  unfold quantSourceL
  apply quant_label_support_add
  · apply quant_label_support_sum
    intro a
    split_ifs
    · apply quant_source_kronecker_dyad_label_row _ _ _ _ _
        (quant_source_single_vec_reality x u xr ur _)
        (quant_source_single_vec_reality x u xr ur _)
      intro r ne
      have ea : l=a := by
        by_contra h
        apply ne
        simp [pairOuter,quantSourceBasis,Pi.single_apply,h]
      subst a
      exact ⟨quant_source_single_carries_span x u l _ ⟨rfl,Or.inl rfl⟩,
        quant_source_single_carries_span x u l _ ⟨rfl,Or.inr rfl⟩⟩
    · intro r; exact Submodule.zero_mem _
  · apply quant_label_support_sum
    intro a
    apply quant_label_support_sum
    intro b
    split_ifs with h
    · apply quant_label_support_smul
      apply quant_source_kronecker_dyad_label_row _ _ _ _ _
        (quant_source_double_vec_reality x u xr ur _ _)
        (quant_source_double_vec_reality x u xr ur _ _)
      have fa : (quantFirstChoice a.2).1=0 := congrArg Prod.fst h.2.1
      have fb : (quantFirstChoice b.2).1=2 := congrArg Prod.fst h.2.2
      have sa : (quantSecondChoice a.2).1=1 := congrArg Prod.snd h.2.1
      have sb : (quantSecondChoice b.2).1=3 := congrArg Prod.snd h.2.2
      intro r ne
      have ac : l=a ∨ l=b := by
        by_contra! e
        apply ne
        simp [symmetricOuter,pairOuter,quantSourceBasis,Pi.single_apply,e.1,e.2]
      have fn : (quantFirstChoice a.2).1≠(quantFirstChoice b.2).1 := by rw [fa,fb]; decide
      have sn : (quantSecondChoice a.2).1≠(quantSecondChoice b.2).1 := by rw [sa,sb]; decide
      rcases ac with e|e
      · subst a
        exact ⟨quant_source_double_carries_span x u l _ _ fn (Or.inl ⟨rfl,Or.inl rfl⟩),
          quant_source_double_carries_span x u l _ _ sn (Or.inl ⟨rfl,Or.inr rfl⟩)⟩
      · subst b
        exact ⟨quant_source_double_carries_span x u l _ _ fn (Or.inr ⟨rfl,Or.inl rfl⟩),
          quant_source_double_carries_span x u l _ _ sn (Or.inr ⟨rfl,Or.inr rfl⟩)⟩
    · intro r; exact Submodule.zero_mem _

#print axioms quant_source_L_marked_support
end
end LeanSuite.PPTSlot

