import Suite.MatroidV22SparsePrivateExtension

open scoped BigOperators
namespace MatroidBounds
noncomputable section
attribute [local instance] Classical.propDecidable
variable {E C B : Type} [Fintype E] [Fintype C] [Fintype B]
  [DecidableEq E] [DecidableEq C] [DecidableEq B]

def sparseLiteralSlack
    (part : C→E→B) (loc : C×B→Finset E→ℕ) (x : E→ℝ) (P : Finset E) : ℝ :=
  let dom (p : C×B) := (Finset.univ : Finset E).filter (fun e => part p.1 e=p.2)
  let pick (p : C×B) := P.filter (fun e => part p.1 e=p.2)
  ∑ p ∈ (Finset.univ : Finset (C×B)).filter (fun p => 1<loc p (dom p)),
    ((loc p (pick p):ℝ)-rankLoad x (actualRankClosure (loc p) (pick p)∩dom p))

structure SparseLiteralResidual
    (R : C→Finset E→ℕ) (part : C→E→B) (loc : C×B→Finset E→ℕ)
    (x : E→ℝ) (P : Finset E) (z : E→ℝ) : Prop where
  box : ∀ e,0≤z e ∧ z e≤x e
  ranks : ∀ c T,(∀ e∈T,finiteContractRank (R c) P {e}=1) →
    rankLoad z T≤finiteContractRank (R c) P T
  loss : rankLoad x Finset.univ-rankLoad z Finset.univ≤sparseLiteralSlack part loc x P

structure SparseLiteralFamilies
    (R : C→Finset E→ℕ) (part : C→E→B) (ordinary : C×B→Prop)
    (q : E→ℝ) (k : ℝ) (S P : Finset E) (z : E→ℝ) (A : E→Finset E) : Prop where
  sub : P⊆S
  disjoint : Set.PairwiseDisjoint (↑(S\P) : Set E) A
  self : ∀ g∈S\P,g∈A g
  free : ∀ g∈S\P,∀ a∈A g,∀ c,finiteContractRank (R c) P {a}=1
  price : ∀ g∈S\P,∀ a∈A g,q a=q g
  mass : ∀ g∈S\P,k-8*(k/1000)≤rankLoad z (A g)
  near : ∀ g∈S\P,∀ a∈A g,k-9*(k/1000)≤rankLoad z (sparseOrdinaryNeighbors part ordinary a∩A g)

/-- Construct a minimum admissible retained pivot set in the fixed
finite direct-sum rank representation used by the source-level transfers. -/
theorem sparse_literal_minimal_state
    (R : C→Finset E→ℕ) (hr : FiniteRankAxioms R)
    (part : C→E→B) (loc : C×B→Finset E→ℕ)
    (hR : ∀ c S,R c S=∑ b : B,loc (c,b) (S.filter (fun e => part c e=b)))
    (h0 : ∀ p,loc p ∅=0)
    (hm : ∀ p,∀ ⦃S T⦄,S⊆T → loc p S≤loc p T)
    (hs : ∀ p S T,loc p (S∪T)+loc p (S∩T)≤loc p S+loc p T)
    (x : E→ℝ) (hx : ∀ e,0≤x e) (hX : ∀ c T,rankLoad x T≤R c T)
    (ordinary : C×B→Prop) (q : E→ℝ) (k : ℝ) (S : Finset E) :
    ∃ P z A,SparseLiteralResidual R part loc x P z ∧
      SparseLiteralFamilies R part ordinary q k S P z A ∧
      ∀ P' z' A',SparseLiteralResidual R part loc x P' z' →
        SparseLiteralFamilies R part ordinary q k S P' z' A' → P.card≤P'.card := by
  classical
  let good (n : ℕ) := ∃ P z A,(P:Finset E).card=n ∧ SparseLiteralResidual R part loc x P z ∧
    SparseLiteralFamilies R part ordinary q k S P z A
  have hEx : ∃ n,good n := by
    obtain ⟨z,hz,_,hzR,hL⟩ := sparse_literal_shrink_residual R hr part loc hR h0 hm hs S S Finset.Subset.rfl
      x (fun _ => 0) hx (fun e => ⟨le_rfl,hx e⟩) hX
      (fun c T _ => by simp [rankLoad])
    refine ⟨S.card,S,z,fun _ => ∅,rfl,⟨hz,hzR,hL⟩,?_⟩
    exact ⟨Finset.Subset.rfl,by simp,by simp,by simp,by simp,by simp,by simp⟩
  obtain ⟨P,z,A,hN,hz,hA⟩ := Nat.find_spec hEx
  exact ⟨P,z,A,hz,hA,fun P' z' A' hz' hA' => hN.symm ▸ Nat.find_min' hEx
    (show good P'.card from ⟨P',z',A',rfl,hz',hA'⟩)⟩

#print axioms sparse_literal_minimal_state
end
end MatroidBounds
