import Suite.PPTV15FormBound
import Suite.PPTV22PureProjector
import Mathlib.Data.Finset.Card
namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators
noncomputable section
variable {J B Q : Type} [Fintype J] [DecidableEq J] [Fintype B] [Fintype Q] [DecidableEq Q]
def seedBobBad (y : J→B→ℂ) (b : B→ℂ) : Finset J :=
  Finset.univ.filter (fun j=>star b ⬝ᵥy j=0)

theorem seed_full_spark_bad_card (y : J→B→ℂ)
    (spark : ∀ S : Finset J, S.card=Fintype.card B→
      Submodule.span ℂ (y '' (S : Set J))=⊤)
    (b : B→ℂ) (b0 : b≠0) : (seedBobBad y b).card < Fintype.card B := by
  classical
  by_contra! nq
  obtain ⟨S,Sb,Sc⟩ := Finset.exists_subset_card_eq nq
  have ok (v : B→ℂ) (h : v∈Submodule.span ℂ (y '' (S:Set J))) : star b ⬝ᵥv=0 := by
    exact Submodule.span_induction
      (fun v hv=>by
        obtain ⟨j,hj,rfl⟩ := hv
        exact (Finset.mem_filter.mp (Sb hj)).2)
      (by simp) (fun x z _ _ h₁ h₂=>by simp [dotProduct_add,h₁,h₂])
      (fun a x _ hx=>by simp [dotProduct_smul,hx]) h
  have bt := ok b (by rw [spark S Sc]; exact Submodule.mem_top)
  have H := form_one_real b
  change star b ⬝ᵥ ((1:Matrix B B ℂ)*ᵥb)=_ at H
  -- The cardinal bound uses orthogonality to the whole span, hence self.
  rw [Matrix.one_mulVec,bt] at H
  have Q0 := (quadSize_pos_of_ne_zero b b0)
  exact (Complex.ofReal_ne_zero.mpr Q0.ne') H.symm

theorem seed_full_spark_simultaneous_triple (y : J→B→ℂ)
    (spark : ∀ S : Finset J, S.card=Fintype.card B→
      Submodule.span ℂ (y '' (S : Set J))=⊤)
    (b : Q→B→ℂ) (bn : ∀ i,b i≠0)
    (enough : Fintype.card Q*(Fintype.card B-1)+3≤Fintype.card J) :
    ∃ T : Finset J, T.card=3 ∧ ∀ j∈T,∀ i,star (b i) ⬝ᵥy j≠0 := by
  classical
  let bad : Finset J := Finset.univ.biUnion (fun i : Q=>seedBobBad y (b i))
  have bc : bad.card≤Fintype.card Q*(Fintype.card B-1) := by
    unfold bad
    apply Finset.card_biUnion_le.trans
    exact (Finset.sum_le_sum (fun i _=>show (seedBobBad y (b i)).card≤Fintype.card B-1 from
      by have h := seed_full_spark_bad_card y spark (b i) (bn i); omega)).trans_eq (by simp)
  have hc : 3≤((Finset.univ : Finset J) \ bad).card := by
    rw [Finset.card_sdiff (Finset.subset_univ _),Finset.card_univ]
    omega
  obtain ⟨T,Tb,Tc⟩ := Finset.exists_subset_card_eq hc
  refine ⟨T,Tc,?_⟩
  intro j hj i eq
  have h := (Finset.mem_sdiff.mp (Tb hj)).2
  apply h
  exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,Finset.mem_filter.mpr ⟨Finset.mem_univ _,eq⟩⟩

#print axioms seed_full_spark_simultaneous_triple
end
end LeanSuite.PPTSlot
