import Suite.MatroidV10FractionalTraceKernel

namespace MatroidBounds
open scoped BigOperators
set_option maxHeartbeats 0
variable {E : Type} [Fintype E] [DecidableEq E]

theorem integer_mass_row_has_no_single_fractional
    (S : Finset E) (x : E → ℝ) (hx : ∀ e, 0≤x e ∧ x e≤1)
    (m : ℕ) (hm : rankLoad x S=m)
    (hn : (S.filter (fun e => 0<x e ∧ x e<1)).Nonempty) :
    2≤(S.filter (fun e => 0<x e ∧ x e<1)).card := by
  classical
  by_contra! hBad
  have hC : (S.filter (fun e => 0<x e ∧ x e<1)).card=1 := by
    have h := Finset.card_pos.mpr hn
    omega
  obtain ⟨e,he⟩ := Finset.card_eq_one.mp hC
  have hMem : e∈S.filter (fun e => 0<x e ∧ x e<1) := by rw [he]; simp
  obtain ⟨heS,he0,he1⟩ := Finset.mem_filter.mp hMem
  let A := (S.erase e).filter (fun e => x e=1)
  have hSum : rankLoad x (S.erase e)=(A.card:ℝ) := by
    unfold rankLoad
    rw [Finset.card_eq_sum_ones,Nat.cast_sum]
    simp only [Nat.cast_one,A,Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro f hf
    by_cases h1 : x f=1
    · simp [h1]
    · have hN : ¬(0<x f ∧ x f<1) := by
        intro h
        have hv : f ∈ S.filter (fun e => 0<x e ∧ x e<1) :=
          Finset.mem_filter.mpr ⟨(Finset.mem_erase.mp hf).2,h⟩
        rw [he,Finset.mem_singleton] at hv
        exact (Finset.mem_erase.mp hf).1 hv
      have h0 : x f=0 := by
        apply le_antisymm _ (hx f).1
        apply le_of_not_gt
        exact fun hp => hN ⟨hp,lt_of_le_of_ne (hx f).2 h1⟩
      simp [h0]
  have hA := Finset.sum_erase_add S x heS
  change rankLoad x (S.erase e)+x e=rankLoad x S at hA
  rw [hSum,hm] at hA
  have hLow : A.card<m := by
    have h : (A.card:ℝ)<m := by linarith only [hA,he0]
    exact_mod_cast h
  have hHigh : m<A.card+1 := by
    have h : (m:ℝ)<(A.card:ℝ)+1 := by linarith only [hA,he1]
    exact_mod_cast h
  omega

#print axioms integer_mass_row_has_no_single_fractional
end MatroidBounds
