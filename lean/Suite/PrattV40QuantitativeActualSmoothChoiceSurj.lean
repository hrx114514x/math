import Suite.PrattV40QuantitativeHistoryTrace
import Suite.PrattResumeFKLActualMatrix

namespace QuantitativePratt
open Classical
open scoped BigOperators
noncomputable section

theorem source_actualSmoothChoice_exists {P : Finset ℕ}
    (hP : ∀ p∈P,p.Prime) (b a : Pratt.PrattFKLState P) (m : ℕ) (hm : 0<m)
    (hMatch : Pratt.prattFKLRowMatch P b a m) (hSmooth : m.primeFactors⊆P) :
    ∃ u : SmoothChoice P hP b, smoothChoiceMultiplier u=m ∧ smoothChoiceNext u=a := by
  let k : Pratt.prattFKLRowSupport b → ℕ := fun p=>m.factorization p.val.val-1
  let f : Pratt.prattFKLRowSupport b → ℕ := fun p=>p.val.val
  have hI : Function.Injective f := fun p q h=>Subtype.ext (Subtype.ext h)
  have hset : (Finset.univ.image f) = m.primeFactors := by
    ext p
    constructor
    · intro hp
      obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp hp
      exact Nat.mem_primeFactors.mpr ⟨hP _ v.val.property,
        (Pratt.pratt_fkl_row_support_iff P hP b a m hMatch v.val).1 v.property,hm.ne'⟩
    · intro hp
      obtain ⟨hPrime,hd,_⟩:=Nat.mem_primeFactors.mp hp
      let v : P := ⟨p,hSmooth hp⟩
      exact Finset.mem_image.mpr ⟨⟨v,(Pratt.pratt_fkl_row_support_iff P hP b a m hMatch v).2 hd⟩,
        Finset.mem_univ _,rfl⟩
  have he : actualSmoothMultiplier b k = m := by
    unfold actualSmoothMultiplier
    calc
      _ = ∏ p : Pratt.prattFKLRowSupport b,p.val.val^(m.factorization p.val.val) := by
        apply Finset.prod_congr rfl
        intro p _
        have hPrime := hP _ p.val.property
        have hd := (Pratt.pratt_fkl_row_support_iff P hP b a m hMatch p.val).1 p.property
        dsimp [k]
        rw [Nat.sub_add_cancel (hPrime.factorization_pos_of_dvd hm.ne' hd)]
      _ = ∏ p∈m.primeFactors,p^(m.factorization p) := by
        rw [←hset,Finset.prod_image (fun p _ q _ h=>hI h)]
      _ = m := by
        rw [←Nat.prod_factorization_eq_prod_primeFactors]
        exact Nat.factorization_prod_pow_eq_self hm.ne'
  have ha := (Pratt.pratt_fkl_row_fiber_mem P hP b a m).2 hMatch
  exact ⟨⟨k,⟨a,he.symm ▸ ha⟩⟩,he,rfl⟩

#print axioms source_actualSmoothChoice_exists
end
end QuantitativePratt
