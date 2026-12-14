import Suite.GlueV12RectEmbed
import Suite.GlueV12MarginalQ
import Suite.GlueV11Place
import Suite.GlueV11Actual

namespace LeanSuite.GlueV10
open scoped Matrix ComplexOrder BigOperators Kronecker
set_option maxHeartbeats 500000
set_option maxRecDepth 3500
set_option linter.unusedSectionVars false

section generic
variable {J K : Type} [Fintype J] [Fintype K] [DecidableEq J] [DecidableEq K]
theorem posDef_of_equiv_principal {T : Matrix J J ℂ} (e : K ≃ J)
    (h : (T.submatrix e e).PosDef) : T.PosDef := by
  classical
  constructor
  · ext i j
    have he := congrFun (congrFun h.isHermitian (e.symm i)) (e.symm j)
    simpa [Matrix.conjTranspose_apply,Matrix.submatrix_apply] using he
  · intro v hv
    let w : K → ℂ := fun k => v (e k)
    have hw : w ≠ 0 := by
      intro hz
      apply hv
      funext i
      have hh := congrFun hz (e.symm i)
      simpa [w] using hh
    have hE : coordinateSlice e *ᵥ w = v := by
      funext i
      rw [coordinateSlice_apply]
      rw [Finset.sum_eq_single (e.symm i)]
      · simp [w]
      · intro j _ hj
        have hk : i ≠ e j := fun hq => hj (e.injective (hq.symm.trans (e.apply_symm_apply i).symm))
        simp [hk]
      · simp
    have hh := h.2 w hw
    change 0 < form (T.submatrix e e) w w at hh
    rwa [← coordinateSlice_compress,pullback_form,hE] at hh

theorem embedding_coordinate (e : J ↪ K) (j : J) :
    embeddingMatrix e *ᵥ Pi.single j 1 = Pi.single (e j) 1 := by
  rw [Matrix.mulVec_single_one]
  funext i
  simp [embeddingMatrix,Pi.single_apply,eq_comm]
end generic

section rectangles
variable {A₁ A₂ B₁ B₂ : Type}
variable [Fintype A₁] [Fintype A₂] [Fintype B₁] [Fintype B₂]
variable [DecidableEq A₁] [DecidableEq A₂] [DecidableEq B₁] [DecidableEq B₂]
local notation "A" => Part A₁ A₂
local notation "B" => Part B₁ B₂
local notation "M₀" => M A₁ A₂ B₁ B₂
local notation "V" => Coord A₁ A₂ B₁ B₂

def entryLeft : Option A₁ ↪ Part A₁ A₂ where
  toFun := Option.map Sum.inl
  inj' := by intro a b; cases a <;> cases b <;> simp

def entryRight : Option A₂ ↪ Part A₁ A₂ where
  toFun := Option.map Sum.inr
  inj' := by intro a b; cases a <;> cases b <;> simp

theorem entryLeft_range (x : Part A₁ A₂) : allowed false x ↔ x ∈ Set.range entryLeft := by
  rcases x with _|(a|b)
  · exact ⟨fun _ => ⟨none,rfl⟩,fun _ => Or.inl rfl⟩
  · exact ⟨fun _ => ⟨some _,rfl⟩,fun _ => Or.inr rfl⟩
  · have h : some (Sum.inr b) ∉ Set.range (entryLeft : Option A₁ ↪ Part A₁ A₂) := by
      rintro ⟨a,ha⟩; cases a <;> simp [entryLeft] at ha
    simp [h,allowed,side]

theorem entryRight_range (x : Part A₁ A₂) : allowed true x ↔ x ∈ Set.range entryRight := by
  rcases x with _|(a|b)
  · exact ⟨fun _ => ⟨none,rfl⟩,fun _ => Or.inl rfl⟩
  · have h : some (Sum.inl a) ∉ Set.range (entryRight : Option A₂ ↪ Part A₁ A₂) := by
      rintro ⟨a,ha⟩; cases a <;> simp [entryRight] at ha
    simp [h,allowed,side]
  · exact ⟨fun _ => ⟨some _,rfl⟩,fun _ => Or.inr rfl⟩

theorem embed_rect_seed {J K : Type} [Fintype J] [Fintype K] [DecidableEq J] [DecidableEq K]
    (i : Bool) (e : J ↪ A) (f : K ↪ B)
    (he : ∀ x, allowed i x ↔ x ∈ Set.range e) (hf : ∀ x, allowed i x ↔ x ∈ Set.range f)
    (j : J) (k : K) (hj : e j = none) (hk : f k = none)
    (X : Matrix (J × K) (J × K) ℂ)
    (hX : X.PosSemidef) (hTX : (localPT X).PosSemidef) (hE : localExtreme X)
    (pX : Pi.single (j,k) 1 ∈ LinearMap.range X.mulVecLin)
    (lX : (marginalL X).PosDef) (rX : (marginalR X).PosDef) :
    let Y : M₀ := localCongr (embeddingMatrix e) (embeddingMatrix f) X
    Y.PosSemidef ∧ (aft Y).PosSemidef ∧ coneExtreme Y ∧
    Y.rank = X.rank ∧ (aft Y).rank = (localPT X).rank ∧
    matRect i Y ∧ pVec ∈ ran Y ∧
    (seedMarginalL i Y).PosDef ∧ (seedMarginalR i Y).PosDef := by
  classical
  let E := embeddingMatrix e
  let F := embeddingMatrix f
  let Y : M₀ := localCongr E F X
  have invE := embedding_adj e
  have invF := embedding_adj f
  have hxP := localCongr_ppt E F hX hTX
  have hcone := localCongr_extreme E F Eᴴ Fᴴ invE invF X hE
  have br1 := localCongr_rank E F Eᴴ Fᴴ invE invF X
  have br2 := localCongr_pt_rank E F Eᴴ Fᴴ invE invF X
  have hrect : matRect i Y := by
    intro a b h
    have hh : a.1 ∉ Set.range e ∨ a.2 ∉ Set.range f ∨
        b.1 ∉ Set.range e ∨ b.2 ∉ Set.range f := by
      rw [← he,← hf,← he,← hf]
      unfold rect allowed at *
      tauto
    exact zero_extend_out e f X a b hh
  have hp : pVec ∈ ran Y := by
    have e : (Pi.single (j,k) 1 : J × K → ℂ) = tensorVec (Pi.single j 1) (Pi.single k 1) :=
      (tensor_coordinate_axes j k).symm
    have ht := localCongr_product_range E F Eᴴ Fᴴ invE invF X pX
    rw [e,kron_on_product,embedding_coordinate,embedding_coordinate,hj,hk,
      tensor_coordinate_axes] at ht
    have eh : (Pi.single (none,none) 1 : V → ℂ) = pVec := by
      ext a
      by_cases h : a = p
      · subst a; simp
      · simp [Pi.single_apply,pVec_else _ h,h,Ne.symm h]
    rwa [eh] at ht
  let e' : J ≃ {a : A // allowed i a} := Equiv.ofBijective
    (fun j => ⟨e j,(he _).mpr ⟨j,rfl⟩⟩)
    ⟨fun j k hh => e.injective (congrArg Subtype.val hh),fun a => by
      obtain ⟨j,hj⟩ := (he a.val).mp a.prop
      exact ⟨j,Subtype.ext hj⟩⟩
  let f' : K ≃ {b : B // allowed i b} := Equiv.ofBijective
    (fun k => ⟨f k,(hf _).mpr ⟨k,rfl⟩⟩)
    ⟨fun j k hh => f.injective (congrArg Subtype.val hh),fun a => by
      obtain ⟨k,hk⟩ := (hf a.val).mp a.prop
      exact ⟨k,Subtype.ext hk⟩⟩
  have hL : (seedMarginalL i Y).PosDef := by
    apply posDef_of_equiv_principal e'
    change ((marginalL Y).submatrix e e).PosDef
    rw [zero_extend_marginalL]
    exact lX
  have hR : (seedMarginalR i Y).PosDef := by
    apply posDef_of_equiv_principal f'
    change ((marginalR Y).submatrix f f).PosDef
    rw [zero_extend_marginalR]
    exact rX
  exact ⟨hxP.1,hxP.2,hcone,br1,br2,hrect,hp,hL,hR⟩

#print axioms embed_rect_seed
end rectangles
end LeanSuite.GlueV10
