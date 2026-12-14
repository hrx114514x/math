import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Finset.BooleanAlgebra
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

namespace MatroidBounds
open scoped BigOperators
variable {E C Ω : Type} [Fintype E] [Fintype C] [Fintype Ω] [DecidableEq E]

def copies (cover : C → Finset E) (e : E) : ℕ :=
  (Finset.univ.filter fun c => e ∈ cover c).card

private theorem sum_inside (s : Finset E) (f : E → ℝ) :
    (∑ e ∈ s, f e) = ∑ e : E, if e ∈ s then f e else 0 := by
  rw [← Finset.sum_filter, Finset.filter_univ_mem]

theorem closure_mass_identity (x : E → ℝ) (s : Finset E) (cover : C → Finset E)
    (hs : ∀ e ∈ s, ∀ c, e ∈ cover c) :
    (∑ c : C, ∑ e ∈ cover c, x e) =
      (∑ e : E, x e) + ((Fintype.card C : ℝ)-1)*(∑ e ∈ s, x e) +
        ∑ e ∈ Finset.univ.filter (fun e : E => e ∉ s), ((copies cover e : ℝ)-1)*x e := by
  have hcopy (e : E) (he : e ∈ s) : copies cover e = Fintype.card C := by
    have heq : Finset.univ.filter (fun c => e ∈ cover c) = Finset.univ := by
      ext c
      simp [hs e he c]
    simp [copies,heq]
  calc
    _ = ∑ e : E, (copies cover e : ℝ)*x e := by
      simp_rw [sum_inside (cover _) x]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro e _
      have hh : (∑ c : C, if e ∈ cover c then x e else 0) =
          ∑ c ∈ Finset.univ.filter (fun c => e ∈ cover c), x e := by
        rw [Finset.sum_filter]
      rw [hh]
      simp [copies, Finset.sum_const, nsmul_eq_mul]
    _ = _ := by
      rw [sum_inside s x, Finset.mul_sum]
      simp only [Finset.sum_filter, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro e _
      by_cases he : e ∈ s
      · simp [he, hcopy e he]
        ring
      · simp [he]
        ring

theorem expected_selected_mass (x : E → ℝ) (μ : Ω → ℝ) (select : Ω → Finset E)
    (τ : ℝ) (hm : ∀ e, (∑ o ∈ Finset.univ.filter (fun o => e ∈ select o), μ o) = x e/τ) :
    (∑ o : Ω, μ o * (∑ e ∈ select o, x e)) = (∑ e : E, (x e)^2)/τ := by
  simp_rw [sum_inside (select _) x, Finset.mul_sum]
  rw [Finset.sum_comm, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro e _
  have hh : (∑ o : Ω, μ o * (if e ∈ select o then x e else 0)) =
      (∑ o ∈ Finset.univ.filter (fun o => e ∈ select o), μ o)*x e := by
    rw [Finset.sum_mul, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro o _
    by_cases h : e ∈ select o <;> simp [h]
  rw [hh,hm]
  ring

theorem expected_selected_card (x : E → ℝ) (μ : Ω → ℝ) (select : Ω → Finset E)
    (τ : ℝ) (hm : ∀ e, (∑ o ∈ Finset.univ.filter (fun o => e ∈ select o), μ o) = x e/τ) :
    (∑ o : Ω, μ o * (select o).card) = (∑ e : E, x e)/τ := by
  have hcard (o : Ω) : ((select o).card : ℝ) = ∑ e : E, if e ∈ select o then 1 else 0 := by
    rw [← Finset.sum_filter, Finset.filter_univ_mem]
    simp
  simp only [hcard, Finset.mul_sum]
  rw [Finset.sum_comm, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro e _
  rw [← hm e, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro o _
  by_cases h : e ∈ select o <;> simp [h]

noncomputable def closureSlack (x : E → ℝ) (select : Ω → Finset E)
    (cover : Ω → C → Finset E) (o : Ω) : ℝ :=
  (Fintype.card C : ℝ)*(select o).card - ∑ c : C, ∑ e ∈ cover o c, x e

noncomputable def duplicateMass (x : E → ℝ) (select : Ω → Finset E)
    (cover : Ω → C → Finset E) (o : Ω) : ℝ :=
  ∑ e ∈ Finset.univ.filter (fun e => e ∉ select o), ((copies (cover o) e : ℝ)-1)*x e

/-- The manuscript's closure-budget equality from actual finite marginals and
    closure membership of selected labels. Neither geometric charging nor the
    existence of the critical maximum-price law is assumed as a theorem. -/
theorem closure_budget (x : E → ℝ) (μ : Ω → ℝ) (select : Ω → Finset E)
    (cover : Ω → C → Finset E) (τ : ℝ) (hτ : τ ≠ 0) (hk : (Fintype.card C : ℝ) ≠ 0)
    (hμ : (∑ o : Ω, μ o) = 1)
    (hm : ∀ e, (∑ o ∈ Finset.univ.filter (fun o => e ∈ select o), μ o) = x e/τ)
    (hcover : ∀ o, ∀ e ∈ select o, ∀ c, e ∈ cover o c) :
    let k : ℝ := Fintype.card C
    let X := ∑ e : E, x e
    let D := k*X - Fintype.card E
    let V := ∑ e : E, (k*x e-1)^2
    (k-1+1/k-τ)*X = (k-1)/k^2*(D+V)+
      τ*(∑ o : Ω, μ o*(closureSlack x select cover o+duplicateMass x select cover o)) := by
  dsimp only
  let k : ℝ := Fintype.card C
  let X : ℝ := ∑ e : E, x e
  let S₂ : ℝ := ∑ e : E, (x e)^2
  have hpt (o : Ω) :
      closureSlack x select cover o+duplicateMass x select cover o =
        k*(select o).card-X-(k-1)*(∑ e ∈ select o, x e) := by
    unfold closureSlack duplicateMass
    rw [closure_mass_identity x (select o) (cover o) (hcover o)]
    dsimp [k,X]
    ring
  have hsum :
      (∑ o : Ω, μ o*(closureSlack x select cover o+duplicateMass x select cover o)) =
        k*(X/τ)-X-(k-1)*(S₂/τ) := by
    simp only [hpt, mul_sub, Finset.sum_sub_distrib]
    rw [show (∑ o : Ω, μ o*(k*(select o).card)) = k*(∑ o : Ω, μ o*(select o).card) by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun o _ => by ring)]
    rw [show (∑ o : Ω, μ o*X) = X by rw [← Finset.sum_mul, hμ,one_mul]]
    rw [show (∑ o : Ω, μ o*((k-1)*(∑ e ∈ select o,x e))) =
        (k-1)*(∑ o : Ω, μ o*(∑ e ∈ select o,x e)) by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun o _ => by ring)]
    rw [expected_selected_card x μ select τ hm, expected_selected_mass x μ select τ hm]
  have hvar : (∑ e : E, (k*x e-1)^2) = k^2*S₂-2*k*X+Fintype.card E := by
    calc
      _ = ∑ e : E, (k^2*(x e)^2-2*k*x e+1) :=
        Finset.sum_congr rfl (fun e _ => by ring)
      _ = _ := by
        rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.mul_sum]
        simp [S₂,X]
  change (k-1+1/k-τ)*X = (k-1)/k^2*(k*X-Fintype.card E+∑ e : E,(k*x e-1)^2)+_
  rw [hsum,hvar]
  have hk' : k ≠ 0 := hk
  field_simp [hk',hτ]
  <;> ring

#print axioms closure_budget
end MatroidBounds
