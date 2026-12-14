import Suite.FranklJoinGrid
import Suite.FranklV10RowGrid
import Mathlib.Data.Fintype.BigOperators

namespace FranklV10JoinRectangle
open Finset FranklThreshold FranklV10RowGrid
open scoped Classical
noncomputable section

variable {I T : Type*} [Fintype I] [DecidableEq I] [DecidableEq T]
abbrev G (n : I → ℕ) := FranklJoinGrid.Grid n

def sizes (n : I → ℕ) (i : I) := n i+1
def value {n : I → ℕ} (x : G n) (i : I) := (x i).val+1

theorem value_admissible {n : I → ℕ} (x : G n) : admissible (sizes n) (value x) := by
  intro i
  have h := (x i).isLt
  unfold sizes value
  omega

def asFin {n : I → ℕ} (x : I → ℕ) (h : admissible (sizes n) x) : G n :=
  fun i => ⟨x i-1,by have hh := h i; dsimp [sizes] at hh; omega⟩

theorem value_asFin {n : I → ℕ} (x : I → ℕ) (h : admissible (sizes n) x) :
    value (asFin x h)=x := by
  ext i
  have hh := (h i).1
  change x i-1+1=x i
  omega

theorem asFin_value {n : I → ℕ} (x : G n) :
    asFin (value x) (value_admissible x)=x := by
  ext i
  simp [asFin,value]

theorem value_le_iff {n : I → ℕ} {x y : G n} : value x≤value y ↔ x≤y := by
  constructor <;> intro h i
  · have hh := h i
    change (x i).val ≤ (y i).val
    dsimp [value] at hh
    omega
  · have hh := h i
    change (x i).val ≤ (y i).val at hh
    dsimp [value]
    omega

/-- Exact product cardinality of a principal absence rectangle counted
under independent uniform inputs on the typed finite grid. -/
def principalEquiv {n : I → ℕ} (u : G n) : {x : G n // x≤u} ≃ ((i:I) → Fin ((u i).val+1)) where
  toFun x i := ⟨(x.1 i).val, Nat.lt_succ_of_le (x.2 i)⟩
  invFun y := ⟨fun i => ⟨(y i).val,(y i).isLt.trans_le (Nat.succ_le_succ (Nat.le_of_lt_succ (u i).isLt))⟩,
    fun i => Nat.le_of_lt_succ (y i).isLt⟩
  left_inv x := by ext i; rfl
  right_inv y := by ext i; rfl

theorem principal_card {n : I → ℕ} (u : G n) :
    (univ.filter (fun x : G n => x≤u)).card = ∏ i, value u i := by
  have hh : (univ.filter (fun x : G n => x≤u)).card = Fintype.card {x : G n // x≤u} := by
    rw [← Fintype.card_coe]
    apply Fintype.card_congr
    exact Equiv.subtypeEquivRight (fun x => by simp)
  rw [hh,Fintype.card_congr (principalEquiv u),Fintype.card_pi]
  simp [value]

theorem input_card (n : I → ℕ) : Fintype.card (G n) = ∏ i,sizes n i := by
  rw [Fintype.card_pi]
  simp [sizes]

def frequency {n : I → ℕ} (F : G n → Finset T) (t : T) : ℝ :=
  (((univ : Finset (G n)).filter (fun x => t∈F x)).card:ℝ)/(Fintype.card (G n):ℝ)

theorem absence_fraction {n : I → ℕ} (F : G n → Finset T) (t : T) :
    1-frequency F t =
      (((univ : Finset (G n)).filter (fun x => t∉F x)).card:ℝ)/(Fintype.card (G n):ℝ) := by
  unfold frequency
  have hN : (Fintype.card (G n):ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero)
  have hp := Finset.filter_card_add_filter_neg_card_eq_card (s := (univ : Finset (G n)))
    (p := fun x => t∈F x)
  have hp' : ((((univ : Finset (G n)).filter (fun x => t∈F x)).card:ℝ)) +
    ((((univ : Finset (G n)).filter (fun x => t∉F x)).card:ℝ)) = (Fintype.card (G n):ℝ) := by
      exact_mod_cast (by simpa using hp)
  let N := (Fintype.card (G n):ℝ)
  let C := (((univ : Finset (G n)).filter (fun x => t∈F x)).card:ℝ)
  change 1-C/N = _
  calc
    _ = (N-C)/N := by rw [sub_div,div_self hN]
    _ = _ := by congr 1; dsimp [N,C]; linarith only [hp']

theorem frequency_of_rectangle {n : I → ℕ} (F : G n → Finset T) (t : T) (u : G n)
    (h : ∀ x,t∉F x ↔ x≤u) :
    1-frequency F t = ∏ i, (value u i:ℝ)/(sizes n i) := by
  rw [absence_fraction]
  have he : (univ.filter (fun x => t∉F x) : Finset (G n)) = univ.filter (fun x => x≤u) := by
    ext x; simp [h]
  rw [he,principal_card,input_card]
  push_cast
  rw [prod_div_distrib]

theorem family_card {n : I → ℕ} (F : G n → Finset T) (hinj : Function.Injective F) :
    (univ.image F).card = ∏ i,sizes n i := by
  rw [card_image_of_injective _ hinj,card_univ,input_card]

end
end FranklV10JoinRectangle
#print axioms FranklV10JoinRectangle.principal_card
#print axioms FranklV10JoinRectangle.frequency_of_rectangle
