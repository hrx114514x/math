import Mathlib.Tactic

namespace FKS
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 800000
set_option linter.unusedSectionVars false
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

/-- Allocate exact plane-line demands in the presence of partial
    blockers: each partially blocked sample names one allowed line,
    while each free sample allows every line. Real nonnegative weights
    suffice, so the same identity is valid before a rational transport. -/
theorem reserve_partial_plane_choices (w : I→ℝ) (caseCode : I→Fin 3) (select : I→J)
    (d : J→ℝ) (hw : ∀ i,0≤w i) (hd : ∀ j,0≤d j)
    (hpartial : ∀ j, (∑ i,if caseCode i=1 then w i else 0)≤d j)
    (hfit : (∑ j,d j)≤
      (∑ i,if caseCode i=1 then w i else 0)+(∑ i,if caseCode i=2 then w i else 0)) :
    ∃ q : I→J→ℝ,
      (∀ i j,0≤q i j) ∧ (∀ i,(∑ j,q i j)≤1) ∧
      (∀ i j,0<q i j → (caseCode i=1 ∧ select i=j) ∨ caseCode i=2) ∧
      ∀ j,(∑ i,w i*q i j)=d j := by
  classical
  let B : ℝ := ∑ i,if caseCode i=1 then w i else 0
  let F : ℝ := ∑ i,if caseCode i=2 then w i else 0
  let used (j : J) := ∑ i,if caseCode i=1 ∧ select i=j then w i else 0
  let rem (j : J) := d j-used j
  have hUsed (j : J) : used j≤B := by
    apply Finset.sum_le_sum
    intro i _
    by_cases h : caseCode i=1 <;> by_cases hh : select i=j <;> simp [h,hh,hw i]
  have hUsedSum : (∑ j,used j)=B := by
    unfold used B
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : caseCode i=1
    · simp [h,Finset.sum_ite_eq,Finset.sum_ite_eq']
    · simp [h]
  have hRem (j : J) : 0≤rem j := sub_nonneg.mpr ((hUsed j).trans (hpartial j))
  have hF : 0≤F := Finset.sum_nonneg (fun i _ => by by_cases h : caseCode i=2 <;> simp [h,hw i])
  have hR : (∑ j,rem j)≤F := by
    simp only [rem,Finset.sum_sub_distrib,hUsedSum]
    exact sub_le_iff_le_add.mpr (by linarith only [hfit])
  let q (i : I) (j : J) : ℝ :=
    (if caseCode i=1 ∧ select i=j then 1 else 0)+
      (if caseCode i=2 then rem j/F else 0)
  refine ⟨q,?_,?_,?_,?_⟩
  · intro i j
    unfold q
    apply add_nonneg
    · split <;> norm_num
    · split <;> simp [div_nonneg (hRem j) hF]
  · intro i
    by_cases h2 : caseCode i=2
    · have h1 : caseCode i≠1 := by rw [h2]; decide
      have Hq (j : J) : q i j=rem j/F := by
        change (if caseCode i=1 ∧ select i=j then 1 else 0) +
          (if caseCode i=2 then rem j/F else 0)=_
        rw [if_neg (fun H => h1 H.1),if_pos h2,zero_add]
      simp only [Hq,← Finset.sum_div]
      by_cases hF0 : F=0
      · simp [hF0]
      · have hFp : 0<F := lt_of_le_of_ne hF (Ne.symm hF0)
        have hL : (∑ j,rem j)/F≤(1:ℝ) := (div_le_iff₀ hFp).mpr (by simpa only [one_mul] using hR)
        exact hL
    · by_cases h1 : caseCode i=1
      · simp [q,h1,h2,Finset.sum_ite_eq,Finset.sum_ite_eq']
      · simp [q,h1,h2]
  · intro i j h
    by_cases h2 : caseCode i=2
    · exact Or.inr h2
    · by_cases h1 : caseCode i=1 ∧ select i=j
      · exact Or.inl h1
      · simp [q,h1,h2] at h
  · intro j
    have H1 (i : I) :
        w i*(if caseCode i=1 ∧ select i=j then (1:ℝ) else 0)=
          if caseCode i=1 ∧ select i=j then w i else 0 := by
      by_cases h : caseCode i=1 ∧ select i=j <;> simp [h]
    have H2 (i : I) : w i*(if caseCode i=2 then rem j/F else 0)=
        (if caseCode i=2 then w i else 0)*(rem j/F) := by
      by_cases h : caseCode i=2 <;> simp [h]
    simp only [q,mul_add,Finset.sum_add_distrib,H1,H2,← Finset.sum_mul]
    change used j + F*(rem j/F)=d j
    by_cases hF0 : F=0
    · have Hj := (Finset.single_le_sum (s:=Finset.univ) (fun i _ => hRem i) (Finset.mem_univ j)).trans hR
      have H0 : rem j=0 := le_antisymm (hF0 ▸ Hj) (hRem j)
      have H := sub_eq_zero.mp H0
      simpa [hF0] using H.symm
    · rw [← mul_div_assoc,mul_div_cancel_left₀ _ hF0]
      unfold rem
      ring

#print axioms reserve_partial_plane_choices
end
end FKS
