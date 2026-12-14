import Suite.PPTV23RationalizeLink
import Suite.PPTV23PPTPerturbChain

namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators ComplexOrder Topology
noncomputable section

def RealPPTLink {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (X : Matrix (A×B) (A×B) ℂ) : Prop :=
  X.PosSemidef ∧ ptWord X=X ∧ ptLabel X=X ∧  ∀ i j,X i j=((X i j).re:ℂ)

inductive RealPPTChain : (n : ℕ) → (A B : Type) → [Fintype A] → [Fintype B] → 
    [DecidableEq A] → [DecidableEq B] → Matrix (A×B) (A×B) ℂ → Prop
  | one {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] [Nonempty A] [Nonempty B]
    {X : Matrix (A×B) (A×B) ℂ} : RealPPTLink X → RealPPTChain 1 A B X
  | cons {n : ℕ} {A D B : Type}
    [Fintype A] [Fintype D] [Fintype B] [DecidableEq A] [DecidableEq D] [DecidableEq B]
    [Nonempty A] [Nonempty D] [Nonempty B]
    {X : Matrix (A×D) (A×D) ℂ} {Y : Matrix (D×B) (D×B) ℂ} :
    RealPPTLink X → RealPPTChain n D B Y → RealPPTChain (n+1) A B (entryContract X Y)

/-- Exact real factorization can be approximated in any open
neighborhood of its actual composition by rational factors with
unchanged dimensions and unchanged number of links. -/
theorem rationalize_real_chain {n : ℕ} {A B : Type} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] {X : Matrix (A×B) (A×B) ℂ}
    (h : RealPPTChain n A B X) (V : Set (Matrix (A×B) (A×B) ℂ))
    (o : IsOpen V) (hv : X∈V) :
    ∃ Y∈V,RationalPPTChain n A B Y := by
  induction h with
  | @one A B fA fB dA dB nA nB X hp =>
    obtain ⟨Y,yV,_,hy⟩ := rationalize_real_PPT_link_in_neighborhood X hp.1 hp.2.1 hp.2.2.1 hp.2.2.2 V o hv
    exact ⟨Y,yV,RationalPPTChain.one hy⟩
  | @cons n A D B fA fD fB dA dD dB nA nD nB X Y hp chain ih =>
    obtain ⟨U,W,ou,ow,xU,yW,all⟩ := entryContract_neighborhood_lift X Y V o hv
    obtain ⟨X',x',_,hp'⟩ := rationalize_real_PPT_link_in_neighborhood X hp.1 hp.2.1 hp.2.2.1 hp.2.2.2 U ou xU
    obtain ⟨Y',y',hy'⟩ := ih W ow yW
    exact ⟨entryContract X' Y',all X' x' Y' y',RationalPPTChain.cons hp' hy'⟩

theorem rationalize_entangled_real_chain {n : ℕ} {A B : Type} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] {X : Matrix (A×B) (A×B) ℂ}
    (h : RealPPTChain n A B X) (hn : ¬productSeparable X) :
    ∃ Y,RationalPPTChain n A B Y ∧ ¬productSeparable Y := by
  obtain ⟨Y,h1,h2⟩ := rationalize_real_chain h ({Y | productSeparable Y}ᶜ) productSeparable_closed.isOpen_compl hn
  exact ⟨Y,h2,h1⟩

#print axioms rationalize_entangled_real_chain
end
end LeanSuite.PPTSlot
