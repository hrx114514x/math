import Suite.PrattV14PrimeCRT

namespace Pratt
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 650000

variable {I K : Type*} [Fintype I] [Field K]

def linearForbiddenRoot (a b : I→K) (i : I) : K := -(b i)/(a i)

theorem linear_eq_zero_iff_root (a b : I→K) (i : I) (ha : a i≠0) (x : K) :
    a i*x+b i=0 ↔ x=linearForbiddenRoot a b i := by
  unfold linearForbiddenRoot
  constructor
  · intro H
    apply (eq_div_iff ha).mpr
    rw [mul_comm]
    linear_combination H
  · rintro rfl
    field_simp [ha]
    ring

theorem linear_forbidden_roots_injective (a b : I→K)
    (ha : ∀ i,a i≠0)
    (hd : ∀ i j,i≠j → a i*b j-a j*b i≠0) :
    Function.Injective (linearForbiddenRoot a b) := by
  intro i j hij
  by_contra H
  let x := linearForbiddenRoot a b i
  have h₁ := (linear_eq_zero_iff_root a b i (ha i) x).mpr rfl
  have h₂ := (linear_eq_zero_iff_root a b j (ha j) x).mpr hij
  apply hd i j H
  linear_combination a i*h₂-a j*h₁

theorem local_linear_forbidden_card [Fintype K] (a b : I→K)
    (ha : ∀ i,a i≠0)
    (hd : ∀ i j,i≠j → a i*b j-a j*b i≠0) :
    Nat.card {x : K // ∃ i, a i*x+b i=0}=Fintype.card I := by
  classical
  let root := linearForbiddenRoot a b
  have hF (x : K) : (∃ i, a i*x+b i=0) ↔ x ∈ (Finset.univ.image root) := by
    constructor
    · rintro ⟨i,hi⟩
      exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,((linear_eq_zero_iff_root a b i (ha i) x).mp hi).symm⟩
    · rintro hx
      obtain ⟨i,_,hi⟩ := Finset.mem_image.mp hx
      exact ⟨i,(linear_eq_zero_iff_root a b i (ha i) x).mpr hi.symm⟩
  rw [Nat.card_eq_fintype_card,Fintype.card_of_subtype _ (fun x => (hF x).symm),
    Finset.card_image_of_injective _ (linear_forbidden_roots_injective a b ha hd), Finset.card_univ]

/-- Every good prime excludes exactly #I residues; across an actual
    squarefree composite modulus these combine independently via CRT.
    This is the exact k^ω(s) multiplicity in the manuscript's sieve. -/
theorem squarefree_linear_forbidden_card (D : ℕ) (hD : Squarefree D)
    (a b : (p : ↥D.primeFactors)→I→ZMod p.val)
    (ha : ∀ p i,a p i≠0)
    (hd : ∀ p i j,i≠j → a p i*b p j-a p j*b p i≠0) :
    Nat.card {x : ZMod D // ∀ p : ↥D.primeFactors, ∃ i,
        a p i * (squarefreeCRT D hD x p) + b p i=0} = (Fintype.card I)^D.primeFactors.card := by
  classical
  let P := ↥D.primeFactors
  letI : NeZero D := ⟨hD.ne_zero⟩
  letI (p : P) : NeZero p.val := ⟨(Nat.prime_of_mem_primeFactors p.prop).ne_zero⟩
  letI (p : P) : Fact p.val.Prime := ⟨Nat.prime_of_mem_primeFactors p.prop⟩
  let E (p : P) := {x : ZMod p.val // ∃ i, a p i*x+b p i=0}
  letI (p : P) : Fintype (E p) := Fintype.ofFinite _
  let C := (squarefreeCRT D hD).subtypeEquiv
    (q:=fun z => ∀ p : P, ∃ i, a p i*z p+b p i=0) (fun _ => Iff.rfl)
  let e : {x : ZMod D // ∀ p : P, ∃ i, a p i*(squarefreeCRT D hD x p)+b p i=0} ≃ ((p : P)→E p) :=
    C.trans
      { toFun := fun x p => ⟨x.val p,x.prop p⟩
        invFun := fun x => ⟨fun p=>(x p).val,fun p=>(x p).prop⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  rw [Nat.card_congr e,Nat.card_eq_fintype_card,Fintype.card_pi]
  have H (p : P) : Fintype.card (E p)=Fintype.card I := by
    rw [← Nat.card_eq_fintype_card]
    exact local_linear_forbidden_card (a p) (b p) (ha p) (hd p)
  simp [H,P]

#print axioms linear_forbidden_roots_injective
#print axioms squarefree_linear_forbidden_card
end
end Pratt
