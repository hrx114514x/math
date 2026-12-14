import Suite.PPTActivationEncodingCopies
import Suite.PPTActivationEncodingSepWitness
import Suite.PPTActivationEncodingLink
namespace PPTActivationEncoding
open LeanSuite.PPTSlot
open PPTActivationEffects PPTActivationFiniteGame
open scoped Matrix Kronecker ComplexOrder BigOperators
noncomputable section
set_option maxHeartbeats 3600000
variable {K Q X Y A B L M : Type}
  [Fintype K] [Nonempty K] [Fintype Q] [Nonempty Q] [DecidableEq Q]
  [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
  [Fintype A] [Fintype B] [Fintype L] [Nonempty L] [Fintype M] [Nonempty M]
  [DecidableEq A] [DecidableEq B] [DecidableEq L] [DecidableEq M]

def EncodingOrthogonalSubset (u : Q→K→ℝ) (k : ℕ) (S : Finset Q) : Prop :=
  S.card = k ∧ (∀ q r : Q, q ∈ S → r ∈ S → q ≠ r → encodingRealGram u q r = 0)

abbrev EncodingCopies (u : Q→K→ℝ) (k : ℕ) :=
  {S : Finset Q // EncodingOrthogonalSubset u k S}

noncomputable instance (u : Q→K→ℝ) (k : ℕ) : Fintype (EncodingCopies u k) :=
  Fintype.ofFinite _

theorem encoding_copies_concrete_surjective_assignment
    (u : Q→K→ℝ) (k : ℕ) (sz : Fintype.card X≤k) :
    ∃ qmap : EncodingCopies u k→Q→X,
      ∀ c x,∃ q∈c.val,qmap c q=x := by
  classical
  have assign (c : EncodingCopies u k) : ∃ f : (↑c.val : Type)→X,Function.Surjective f := by
    have s : Fintype.card X≤Fintype.card (↑c.val : Type) := by
      simpa [Fintype.card_coe,c.property.1] using sz
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le s
    exact ⟨Function.invFun e,Function.invFun_surjective e.injective⟩
  choose f sf using assign
  refine ⟨fun c q=>if e : q∈c.val then f c ⟨q,e⟩ else Classical.choice inferInstance,?_⟩
  intro c x
  obtain ⟨q,eq⟩ := sf c x
  refine ⟨q.val,q.property,?_⟩
  simpa only [dif_pos q.property] using eq

/-- The exact source outer encoding with actual independent tensor copies
and both finite question surjections. The finite orthogonal-family criterion
and projective realization remain explicit here. -/
theorem source_encoding_with_finite_orthogonality_family
    (u : Q→K→ℝ) (hu : ∀ q,∑ k,u q k^2=1) (k : ℕ)
    (kx : Fintype.card X≤k) (ky : Fintype.card Y≤k)
    (dense : ∀ W : Finset Q, (Fintype.card Q:ℝ)/(Fintype.card K:ℝ)≤W.card →
      ∃ S : Finset Q, S ⊆ W ∧ EncodingOrthogonalSubset u k S)
    (Ω : Matrix (A×B) (A×B) ℂ) (hΩ : Ω.trace=1)
    (U : X→L→Matrix A A ℂ) (V : Y→M→Matrix B B ℂ)
    (up : ∀ x,POVM (U x)) (vp : ∀ y,POVM (V y))
    (uPr : ∀ x a,OrthogonalProjection (U x a)) (vPr : ∀ y b,OrthogonalProjection (V y b))
    (uC : ∀ x a b,Commute (U x a) (U x b)) (vC : ∀ x a b,Commute (V x a) (V x b))
    (lose : ∀ f : X→L,∀ g : Y→M,∃ x y,weight Ω (U x (f x)) (V y (g y))=0) :
    let T := EncodingCopies u k
    ∃ F : Matrix (Q×(T→L)) (Q×(T→L)) ℂ→ₗ[ℂ] Matrix (T→A) (T→A) ℂ,
    ∃ G : Matrix (T→B) (T→B) ℂ→ₗ[ℂ] Matrix (Q×(T→M)) (Q×(T→M)) ℂ,
      PPTActivationRepresented.PPTChoiPositive (PPTChoi.choi F) ∧
      PPTActivationRepresented.PPTChoiPositive (PPTChoi.choi G) ∧
      ¬PPTProductKernel.Sep
        (PPTChoi.choi (G.comp ((mapFromChoi (partyTensorPower (fun _ : T=>Ω))).comp F))) := by
  classical
  dsimp only
  let T := EncodingCopies u k
  obtain ⟨ma,sa⟩ := encoding_copies_concrete_surjective_assignment u k kx
  obtain ⟨mb,sb⟩ := encoding_copies_concrete_surjective_assignment u k ky
  let S : T→Finset Q := Subtype.val
  let il : L := Classical.choice inferInstance
  let im : M := Classical.choice inferInstance
  let P : Q×(T→L)→Matrix (T→A) (T→A) ℂ := fun p=>assignmentTensor S ma U il p.1 p.2
  let H : Q×(T→M)→Matrix (T→B) (T→B) ℂ := fun p=>assignmentTensor S mb V im p.1 p.2
  let C := partyTensorPower (fun _ : T=>Ω)
  have trC : C.trace=1 := by simp [C,partyTensorPower_trace,hΩ]
  have orth (c : T) (q r : Q) (hq : q∈S c) (hr : r∈S c) (n : q≠r) :
      encodingRealGram u q r=0 := c.property.2 q r hq hr n
  have pP (x : Q×(T→L)) : OrthogonalProjection (P x) :=
    assignmentTensor_projection S ma U il uPr x.1 x.2
  have hP (x : Q×(T→M)) : OrthogonalProjection (H x) :=
    assignmentTensor_projection S mb V im vPr x.1 x.2
  have po (q : Q) : ∑ a,P (q,a)=1 := (assignmentTensor_povm S ma U il up q).2
  have ho (q : Q) : ∑ a,H (q,a)=1 := (assignmentTensor_povm S mb V im vp q).2
  have pComm (x y : Q×(T→L)) (nz : encodingRealGram u x.1 y.1≠0) :
      P x*P y=P y*P x := (assignmentTensor_commutes u S ma U il uC orth x.1 y.1 x.2 y.2 nz).eq
  have hComm (x y : Q×(T→M)) (nz : encodingRealGram u x.1 y.1≠0) :
      H x*H y=H y*H x := (assignmentTensor_commutes u S mb V im vC orth x.1 y.1 x.2 y.2 nz).eq
  obtain ⟨F,G,f,g,re⟩:= outer_encoded_choi_factorizations_PPT u Prod.fst Prod.fst P H
    (fun x=>(pP x).1) (fun x=>(hP x).1) pComm hComm C
  refine ⟨F,G,f,g,?_⟩
  change ¬PPTProductKernel.Sep (PPTChoi.choi (G.comp ((mapFromChoi C).comp F)))
  rw [←re]
  apply nonseparable_of_encoding_compressed_support u hu
  · exact outer_encoding_actual_gram_compression u P H (fun x=>(pP x).1)
      (fun x=>(hP x).1) po ho C trC
  · intro W card af bf
    obtain ⟨s,inside,so⟩:=dense W card
    let c : T := ⟨s,so⟩
    obtain ⟨q,r,e⟩:=assigned_tensor_large_support_forces_losing S ma mb U V il im Ω
      lose W c inside (sa c) (sb c) af bf
    refine ⟨q,r,?_⟩
    rw [outer_encoding_diagonal_born u hu Prod.fst Prod.fst P H pP hP C]
    exact e

#print axioms encoding_copies_concrete_surjective_assignment
#print axioms source_encoding_with_finite_orthogonality_family
end
end PPTActivationEncoding
