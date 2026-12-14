import Suite.RankV10SaturatedAxisExactLines
import Mathlib.Data.Nat.Choose.Sum
namespace PPTRank
open scoped BigOperators Classical
set_option maxHeartbeats 3000000
/-- The original saturated exterior weight cannot fit on a single
projective line when each singular slice weight is below n. -/
theorem old_exterior_saturation_forces_total_weight_strictly_above_line_cap
    {I : Type*} [Fintype I] (k : I → ℕ) (n : ℕ) (hn : 0<n)
    (hSmall : ∀ i,k i<n)
    (hCount : (∑ i,(k i+1).choose 2)=(n+1).choose 2) :
    n < ∑ i,k i := by
  classical
  by_contra H
  have hMass := le_of_not_gt H
  have hchoose (z : ℕ) : 2*(z+1).choose 2 = z*(z+1) := by
    rw [Nat.choose_two_right]
    have even : 2∣(z+1)*z := even_iff_two_dvd.mp
      (by simpa only [Nat.mul_comm (z+1) z] using Nat.even_mul_succ_self z)
    have D := Nat.div_mul_cancel even
    simpa [Nat.add_sub_cancel,Nat.mul_comm] using D
  have G : (∑ i,k i*(k i+1)) = n*(n+1) := by
    simp_rw [←hchoose]
    rw [←Finset.mul_sum,hCount]
  have W : (∑ i,k i*(k i+1))≤n*∑ i,k i := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    rw [Nat.mul_comm n]
    exact Nat.mul_le_mul_left _ (hSmall i)
  have hh := W.trans (Nat.mul_le_mul_left n hMass)
  rw [G] at hh
  exact (not_le_of_gt (Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self n) hn)) hh

theorem actual_old_exterior_labels_have_independent_triple
    {A I : Type*} [AddCommGroup A] [Module ℂ A] [FiniteDimensional ℂ A] [Fintype I]
    (x : I → A) (k : I → ℕ) (n : ℕ) (hn : 0<n)
    (hSmall : ∀ i,k i<n)
    (hCount : (∑ i,(k i+1).choose 2)=(n+1).choose 2)
    (hPair : ∀ i j, i≠j → LinearIndependent ℂ (![x i,x j] : Fin 2 → A))
    (hLine : ∀ P : Submodule ℂ A, Module.finrank ℂ P=2 →
      (∑ i, if x i∈P then k i else 0)≤n) :
    ∃ i j l, LinearIndependent ℂ (![x i,x j,x l] : Fin 3 → A) := by
  classical
  have hMass := old_exterior_saturation_forces_total_weight_strictly_above_line_cap k n hn hSmall hCount
  obtain ⟨i,j,hij,_,_⟩ : ∃ i j : I, i≠j ∧ True ∧ True := by
    have hPoss : ∃ i : I, True := by
      by_contra! he
      letI : IsEmpty I := ⟨fun i => he i trivial⟩
      simp at hMass
    obtain ⟨i,_⟩ := hPoss
    by_cases h : ∃ j : I,j≠i
    · obtain ⟨j,hj⟩ := h
      exact ⟨i,j,Ne.symm hj,trivial,trivial⟩
    · exfalso
      have H : (∑ j,k j)=k i := by
        apply Finset.sum_eq_single i
        · intro j _ hj
          exact (h ⟨j,hj⟩).elim
        · simp
      rw [H] at hMass
      exact (not_lt_of_ge (hSmall i).le) hMass
  let P := Submodule.span ℂ ({x i,x j}:Set A)
  have hR : Set.range (![x i,x j] : Fin 2 → A)={x i,x j} := by
    ext v
    simp only [Set.mem_range,Set.mem_insert_iff,Set.mem_singleton_iff]
    constructor
    · rintro ⟨u,rfl⟩
      fin_cases u <;> simp
    · rintro (rfl|rfl)
      · exact ⟨0,rfl⟩
      · exact ⟨1,rfl⟩
  have hDim := finrank_span_eq_card (hPair i j hij)
  rw [hR,Fintype.card_fin] at hDim
  obtain ⟨l,hl⟩ : ∃ l,x l∉P := by
    by_contra! H
    have h := hLine P hDim
    simp [H] at h
    exact (not_lt_of_ge h) hMass
  refine ⟨i,j,l,?_⟩
  apply Fintype.linearIndependent_iff.mpr
  intro c H
  rw [Fin.sum_univ_three] at H
  change c 0 • x i+c 1 • x j+c 2 • x l=0 at H
  have hl0 : c 2=0 := by
    by_cases h₀ : c 2=0
    · exact h₀
    exfalso
    apply hl
    have G : c 2 • x l=-(c 0 • x i+c 1 • x j) := eq_neg_of_add_eq_zero_right H
    have hp : c 2 • x l∈P := by
      rw [G]
      exact P.neg_mem (P.add_mem (P.smul_mem _ (Submodule.subset_span (by simp)))
        (P.smul_mem _ (Submodule.subset_span (by simp))))
    exact (Submodule.smul_mem_iff _ h₀).mp hp
  have E := (LinearIndependent.pair_iff.mp (hPair i j hij)) _ _
    (by simpa [hl0] using H)
  intro a
  fin_cases a
  · exact E.1
  · exact E.2
  · exact hl0
#print axioms old_exterior_saturation_forces_total_weight_strictly_above_line_cap
#print axioms actual_old_exterior_labels_have_independent_triple
end PPTRank

