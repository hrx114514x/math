import Suite.FranklV10ShiftSmoothing

namespace FranklV10ShiftRows
open Finset FranklV10ShiftTensor
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]
abbrev Word (I : Type*) := I → Bool

def baseRows (F : Finset (Word I)) (k : ℕ) : Finset (Fin k → Word I) :=
  Finset.univ.filter (fun x => ∀ r, x r ∈ F)

def zeroRows (I : Type*) (k : ℕ) : Fin k → Word I := fun _ _ => false

def smoothedSupport (F : Finset (Word I)) (k : ℕ) :=
  insert (zeroRows I k) (baseRows F k)

def rowJoin (x y : Fin k → Word I) : Fin k → Word I := fun r i => x r i || y r i

theorem baseRows_card (F : Finset (Word I)) (k : ℕ) :
    (baseRows F k).card = F.card ^ k := by
  let e : {x // x ∈ baseRows F k} ≃ (Fin k → {x // x ∈ F}) :=
    { toFun := fun x r => ⟨x.1 r,(Finset.mem_filter.mp x.2).2 r⟩
      invFun := fun x => ⟨fun r => (x r).1,Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun r => (x r).2⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  simpa [Fintype.card_fun] using Fintype.card_congr e

theorem smoothedSupport_card (F : Finset (Word I)) (k : ℕ) :
    (smoothedSupport F k).card ≤ F.card ^ k + 1 := by
  unfold smoothedSupport
  rw [←baseRows_card F k]
  classical
  by_cases h : zeroRows I k ∈ baseRows F k
  · rw [Finset.insert_eq_of_mem h]; omega
  · rw [Finset.card_insert_of_not_mem h]

theorem smoothedSupport_union_closed (F : Finset (Word I)) (k : ℕ)
    (hF : ∀ ⦃x y : Word I⦄, x∈F → y∈F → (fun i => x i || y i)∈F)
    {x y : Fin k → Word I} (hx : x ∈ smoothedSupport F k)
    (hy : y ∈ smoothedSupport F k) :
    rowJoin x y ∈ smoothedSupport F k := by
  rcases Finset.mem_insert.mp hx with hx | hx
  · subst x
    simpa [rowJoin,zeroRows] using hy
  rcases Finset.mem_insert.mp hy with hy | hy
  · subst y
    have he : rowJoin x (zeroRows I k) = x := by ext r i; simp [rowJoin,zeroRows]
    rw [he]
    exact Finset.mem_insert_of_mem hx
  exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr
    ⟨Finset.mem_univ _,fun r => hF ((Finset.mem_filter.mp hx).2 r) ((Finset.mem_filter.mp hy).2 r)⟩)

theorem tensor_zero_off_baseRows (F : Finset (Word I)) (k : ℕ)
    (p : Word I → ℝ) (hp : ∀ x, x ∉ F → p x = 0)
    (x : Fin k → Word I) (hx : x ∉ baseRows F k) : tensorMass p k x = 0 := by
  classical
  have hh : ¬ ∀ r, x r∈F := fun h => hx (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
  obtain ⟨r,hr⟩ := not_forall.mp hh
  exact Finset.prod_eq_zero (Finset.mem_univ r) (hp (x r) hr)

end
end FranklV10ShiftRows
#print axioms FranklV10ShiftRows.baseRows_card
#print axioms FranklV10ShiftRows.smoothedSupport_card
#print axioms FranklV10ShiftRows.smoothedSupport_union_closed
#print axioms FranklV10ShiftRows.tensor_zero_off_baseRows
