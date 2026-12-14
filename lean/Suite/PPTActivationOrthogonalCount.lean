import Suite.PPTActivationOrthogonalSigns
import Mathlib.Data.Nat.Choose.Sum
namespace PPTActivationOrthogonal
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 3300000
variable {D : Type} [Fintype D] [DecidableEq D]

abbrev BalancedSets (D : Type) [Fintype D] [DecidableEq D] (p : ℕ) :=
  {S : Finset D // S.card=2*p}
abbrev AnchoredSets (D : Type) [Fintype D] [DecidableEq D] (p : ℕ) (q : D) :=
  {S : Finset D // S.card=2*p ∧ q∈S}

theorem count_sets_of_card (n : ℕ) :
    Fintype.card {S : Finset D // S.card=n}=(Fintype.card D).choose n := by
  classical
  let e : {S : Finset D // S.card=n} ≃ ↥((Finset.univ:Finset D).powersetCard n) :=
    Equiv.subtypeEquivRight fun S=>by simp [Finset.mem_powersetCard]
  rw [Fintype.card_congr e,Fintype.card_coe,Finset.card_powersetCard,Finset.card_univ]

theorem count_squarefree_sets (p : ℕ) (p0 : 0<p) :
    Fintype.card {S : Finset D // S.card≤p-1}=
      ∑ j∈Finset.range p,(Fintype.card D).choose j := by
  classical
  have pn : ∀ S : Finset D, S.card≤p-1 → S.card<p := by
    intro S hs
    omega
  let e : {S : Finset D // S.card≤p-1} ≃ Σ j : Fin p,{S : Finset D // S.card=j.val} :=
    { toFun := fun S=>⟨⟨S.val.card,pn S.val S.property⟩,⟨S.val,rfl⟩⟩
      invFun := fun d=>⟨d.2.val,by rw [d.2.property]; have h := d.1.isLt; omega⟩
      left_inv := fun _=>rfl
      right_inv := by
        rintro ⟨j,S,hS⟩
        simp only
        have eq : (⟨S.card,pn S (by rw [hS]; have h := j.isLt; omega)⟩ : Fin p)=j := Fin.ext hS
        cases j
        cases hS
        rfl }
  rw [Fintype.card_congr e,Fintype.card_sigma]
  simp_rw [count_sets_of_card]
  rw [Fin.sum_univ_eq_sum_range]

theorem anchored_sets_half {p : ℕ} (dim : Fintype.card D=4*p) (anchor : D) :
    2*Fintype.card (AnchoredSets D p anchor)=(4*p).choose (2*p) := by
  classical
  have ccard (S : Finset D) (h : S.card=2*p) : Sᶜ.card=2*p := by
    rw [Finset.card_compl,dim,h]
    omega
  let e : Bool×AnchoredSets D p anchor ≃ BalancedSets D p :=
    { toFun := fun x => if x.1 then ⟨x.2.val,x.2.property.1⟩
          else ⟨x.2.valᶜ,ccard x.2.val x.2.property.1⟩
      invFun := fun S=> if h : anchor∈S.val then (true,⟨S.val,S.property,h⟩)
          else (false,⟨S.valᶜ,ccard S.val S.property,by simp [h]⟩)
      left_inv := by
        rintro ⟨b,S⟩
        have h := S.property.2
        cases b <;> simp [h]
      right_inv := by
        intro S
        by_cases e : anchor∈S.val <;> simp [e] }
  have r := Fintype.card_congr e
  rw [Fintype.card_prod,Fintype.card_bool] at r
  rwa [count_sets_of_card,dim] at r

theorem anchored_sets_exp_lower {p : ℕ} (dim : Fintype.card D=4*p) (anchor : D) :
    16^p≤(4*p+1)*2*Fintype.card (AnchoredSets D p anchor) := by
  rw [Nat.mul_assoc,anchored_sets_half dim anchor]
  have h := Nat.four_pow_le_two_mul_add_one_mul_central_binom (2*p)
  convert h using 1 <;> try ring
  · rw [pow_mul,pow_two,←mul_pow]
    norm_num

#print axioms count_squarefree_sets
#print axioms anchored_sets_half
#print axioms anchored_sets_exp_lower
end
end PPTActivationOrthogonal
