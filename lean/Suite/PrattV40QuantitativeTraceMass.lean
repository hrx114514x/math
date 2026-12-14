import Suite.PrattWord
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic

namespace QuantitativePratt
open scoped BigOperators

/-- Given fixed multipliers and offset, there are at most the product of
`p-1` over the retained coordinates dividing the product possible unit
endpoints. At every other retained coordinate affine cancellation fixes
the endpoint. -/
theorem affine_unit_endpoint_count (P : Finset ℕ) (M C : ℕ)
    (b : ℕ → ℕ) (X : Finset (P → ℕ))
    (hp : ∀ p : P, (p.val).Prime)
    (hX : ∀ u ∈ X, ∀ p : P, 0 < u p ∧ u p < p.val ∧
      b p.val ≡ C + M * u p [MOD p.val]) :
    X.card ≤ ∏ p : P, if p.val ∣ M then p.val - 1 else 1 := by
  classical
  let R := fun p : P => if p.val ∣ M then p.val - 1 else 1
  let f (u : X) (p : P) : Fin (R p) :=
    if h : p.val ∣ M then
      ⟨u.val p - 1, by
        have hu := hX u.val u.property p
        simp only [R, if_pos h]
        omega⟩
    else ⟨0, by simp [R,h]⟩
  have hinj : Function.Injective f := by
    intro u v huv
    apply Subtype.ext
    funext p
    have hu := hX u.val u.property p
    have hv := hX v.val v.property p
    by_cases h : p.val ∣ M
    · have hh := congrArg Fin.val (congrFun huv p)
      simp only [f, dif_pos h] at hh
      omega
    · have hh := (hu.2.2).symm.trans hv.2.2
      have hh' := Nat.ModEq.add_left_cancel' C hh
      have hcop := (hp p).coprime_iff_not_dvd.2 h
      have he := Nat.ModEq.cancel_left_of_coprime hcop hh'
      simpa only [Nat.ModEq, Nat.mod_eq_of_lt hu.2.1, Nat.mod_eq_of_lt hv.2.1] using he
  have hcard := Fintype.card_le_of_injective f hinj
  simpa only [Fintype.card_coe, Fintype.card_pi, Fintype.card_fin, R] using hcard

/-- Given a terminal state, there is at most one full normalized state
history for a specified multiplier word. -/
inductive NormalizedTrace (P : Finset ℕ) :
    List ℕ → (P → ℕ) → List (P → ℕ) → Prop
  | nil (z : P → ℕ) : NormalizedTrace P [] z [z]
  | cons {ms z tail} (m : ℕ) (a q : P → ℕ)
      (ha : ∀ p : P, a p < p.val)
      (step : ∀ p : P, a p ≡ 1 + m * q p [MOD p.val])
      (next : NormalizedTrace P ms z (q :: tail)) :
      NormalizedTrace P (m :: ms) z (a :: q :: tail)

theorem trace_of_word_endpoint_unique {P : Finset ℕ} {w : List ℕ}
    {z : P → ℕ} {s t : List (P → ℕ)}
    (hs : NormalizedTrace P w z s) (ht : NormalizedTrace P w z t) : s = t := by
  induction hs generalizing t with
  | nil z => cases ht; rfl
  | @cons ms z tail m a q ha step next ih =>
    cases ht with
    | @cons _ _ tail' _ a' q' ha' step' next' =>
      have h := ih next'
      have hq := (List.cons.inj h).1
      subst q'
      have he : a = a' := by
        funext p
        have hh := (step p).trans (step' p).symm
        simpa only [Nat.ModEq, Nat.mod_eq_of_lt (ha p), Nat.mod_eq_of_lt (ha' p)] using hh
      rw [he,h]

theorem normalized_trace_affine {P : Finset ℕ} {w : List ℕ}
    {z : P → ℕ} {s : List (P → ℕ)}
    (ht : NormalizedTrace P w z s) {a : P → ℕ}
    (ha : s.head? = some a) (p : P) :
    a p ≡ Pratt.wordOffset w + Pratt.wordMultiplier w * z p [MOD p.val] := by
  induction ht generalizing a with
  | nil z =>
    have hh : z = a := by simpa using ha
    subst a
    simp only [Pratt.wordOffset_nil, Pratt.wordMultiplier_nil, one_mul, zero_add]
    exact Nat.ModEq.rfl
  | @cons ms z tail m a' q ha' step next ih =>
    have hh : a' = a := by simpa using ha
    subst a
    refine (step p).trans ?_
    convert ((ih (a := q) rfl).mul_left m).add_left 1 using 1
    simp only [Pratt.wordOffset_cons, Pratt.wordMultiplier_cons]
    ring

/-- Exact fixed-word conditional mass when each trace carries weight `1/M`,
as in the smooth backwards transition of the manuscript. -/
theorem normalized_trace_fixed_word_mass (P : Finset ℕ) (w : List ℕ)
    (a : P → ℕ) (X : Finset ((P → ℕ) × List (P → ℕ)))
    (hp : ∀ p : P, p.val.Prime) (hM : 0 < Pratt.wordMultiplier w)
    (hX : ∀ u ∈ X, NormalizedTrace P w u.1 u.2 ∧ u.2.head? = some a ∧
      ∀ p : P, 0 < u.1 p ∧ u.1 p < p.val) :
    (∑ _ ∈ X, (1 : ℝ) / Pratt.wordMultiplier w) ≤
      (∏ p : P, (if p.val ∣ Pratt.wordMultiplier w then (p.val - 1 : ℕ) else 1) : ℕ) /
      (Pratt.wordMultiplier w : ℝ) := by
  classical
  have hinj : Set.InjOn Prod.fst (↑X : Set ((P → ℕ) × List (P → ℕ))) := by
    intro u hu v hv he
    apply Prod.ext he
    exact trace_of_word_endpoint_unique (hX u hu).1 (he ▸ (hX v hv).1)
  let M := Pratt.wordMultiplier w
  have hh := affine_unit_endpoint_count P M (Pratt.wordOffset w) (fun p =>
    if h : p ∈ P then a ⟨p,h⟩ else 0) (X.image Prod.fst) hp (by
      intro u hu p
      obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hu
      have hr' := hX r hr
      exact ⟨(hr'.2.2 p).1, (hr'.2.2 p).2, by
        simpa only [dif_pos p.property] using normalized_trace_affine hr'.1 hr'.2.1 p⟩)
  rw [Finset.card_image_of_injOn hinj] at hh
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one_div]
  exact div_le_div_of_nonneg_right (by exact_mod_cast hh) (by exact_mod_cast hM.le)

#print axioms normalized_trace_affine
#print axioms normalized_trace_fixed_word_mass

#print axioms trace_of_word_endpoint_unique

#print axioms affine_unit_endpoint_count
end QuantitativePratt
