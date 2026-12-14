import Suite.FranklStrictPerturbation

namespace FranklScalarNoLocalMax
open Finset Real FranklPivotPrice FranklStrictPerturbation
open scoped Classical
noncomputable section

def objective (n : ℕ) (x c : ℕ → ℝ) : ℝ :=
  (∑ j ∈ range n, log (x j))/(n:ℝ) +
    ∑ j ∈ range (n-1), charge n ((j:ℝ)+1) (c j)

theorem objective_update (n i : ℕ) (x c : ℕ → ℝ) (t : ℝ)
    (hi : i<n-1) (hx : ∀ j < n, 0 < x j) (hM : 0 < multiplier x c i t) :
    objective n (fun j => x j / multiplier x c i t) (Function.update c i t) =
      objective n x c + (charge n ((i:ℝ)+1) t-charge n ((i:ℝ)+1) (c i))
        - log (multiplier x c i t) := by
  have hn : (n:ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hL : (∑ j ∈ range n, log (x j / multiplier x c i t)) =
      (∑ j ∈ range n, log (x j)) - (n:ℝ)*log (multiplier x c i t) := by
    calc
      _ = ∑ j ∈ range n, (log (x j) - log (multiplier x c i t)) := by
        apply sum_congr rfl
        intro j hj
        exact log_div (hx j (mem_range.mp hj)).ne' hM.ne'
      _ = _ := by rw [sum_sub_distrib]; simp [nsmul_eq_mul]
  have hC : (∑ j ∈ range (n-1), charge n ((j:ℝ)+1) (Function.update c i t j)) =
      (∑ j ∈ range (n-1), charge n ((j:ℝ)+1) (c j)) +
        (charge n ((i:ℝ)+1) t-charge n ((i:ℝ)+1) (c i)) := by
    have hm : i ∈ range (n-1) := mem_range.mpr hi
    rw [← (range (n-1)).sum_erase_add (fun j => charge n ((j:ℝ)+1) (Function.update c i t j)) hm,
      ← (range (n-1)).sum_erase_add (fun j => charge n ((j:ℝ)+1) (c j)) hm,Function.update_self]
    have h := sum_congr (rfl : (range (n-1)).erase i = (range (n-1)).erase i)
      (fun j hj => congrArg (charge n ((j:ℝ)+1))
        (Function.update_of_ne (ne_of_mem_erase hj) t c))
    rw [h]
    ring
  unfold objective
  rw [hL,hC,sub_div,mul_div_cancel_left₀ _ hn]
  ring

/-- No normalized optimizer can carry an interior coefficient on a fixed
branch before every tight prefix. This is the actual finite scalar objective
from Lemma 2, and the improving perturbation keeps positivity, order,
coefficient feasibility, and every original normalized prefix budget. -/
theorem no_local_max (n i : ℕ) (x c : ℕ → ℝ) (U W ρ : ℝ)
    (hi : i < n-1) (hx : ∀ j < n, 0 < x j) (ho : Antitone x)
    (hc : ∀ j < n-1, 0 ≤ c j ∧ c j ≤ 1) (hci : 0 < c i) (hci' : c i < 1)
    (hB : ∀ j < n, budget x c j ≤ 1)
    (hsl : ∀ j < n, (j ≤ i) → budget x c j < 1)
    (hT : ∃ j < n, (i < j) ∧ budget x c j=1)
    (hρ : 0 < ρ) (hW : 0 ≤ W)
    (hbranch : ∀ t, |t-c i| < ρ → charge n ((i:ℝ)+1) t = localPrice U W t) :
    ∃ x' c' : ℕ → ℝ, (∀ j < n, 0 < x' j) ∧ Antitone x' ∧
        (∀ j < n-1, 0 ≤ c' j ∧ c' j ≤ 1) ∧
        (∀ j < n, budget x' c' j ≤ 1) ∧ objective n x c < objective n x' c' := by
  have hxi := hx i (by omega)
  let P := (range n).filter (fun j : ℕ => j ≤ i)
  obtain ⟨δ,hδ,hsl'⟩ := uniform_slack P (budget x c) (by
    intro j hj
    obtain ⟨hj,hi⟩ := mem_filter.mp hj
    exact hsl j (mem_range.mp hj) hi)
  let ε := min (ρ/2) (min (c i/2) (min ((1-c i)/2) (min (δ/x i) (1/(2*x i)))))
  have he : 0 < ε := by
    dsimp [ε]
    apply lt_min (by positivity)
    apply lt_min (by positivity)
    apply lt_min (by linarith)
    exact lt_min (by positivity) (by positivity)
  have hρ' : ε ≤ ρ/2 := min_le_left _ _
  have h0 : ε ≤ c i/2 := (min_le_right _ _).trans (min_le_left _ _)
  have h1 : ε ≤ (1-c i)/2 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδ' : ε*x i ≤ δ := by
    apply (le_div_iff₀ hxi).mp
    exact (min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _)))
  have hhalf : ε*x i ≤ 1/2 := by
    apply (le_div_iff₀ hxi).mp
    rw [div_div]
    exact (min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_right _ _)))
  let l := c i-ε
  let r := c i+ε
  have hFE (t : ℝ) (ht : t=l ∨ t=r) :
      0 ≤ t ∧ t<1 ∧ |t-c i|<ρ ∧ 0 < multiplier x c i t ∧
      (∀ j < n, (j ≤ i) → budget x c j ≤ multiplier x c i t) := by
    have ha : |t-c i|=ε := by
      rcases ht with rfl | rfl
      · rw [show l-c i = -ε by dsimp [l]; ring,abs_neg,abs_of_pos he]
      · rw [show r-c i = ε by dsimp [r]; ring,abs_of_pos he]
    have hM1 : 1-ε*x i ≤ multiplier x c i t := by
      unfold multiplier
      rcases ht with rfl | rfl
      · dsimp [l]
        ring_nf
        exact le_rfl
      · dsimp [r]
        nlinarith [mul_nonneg he.le hxi.le]
    refine ⟨?_,?_,by rw [ha];linarith,by linarith,?_⟩
    · rcases ht with rfl | rfl <;> dsimp [l,r] <;> linarith
    · rcases ht with rfl | rfl <;> dsimp [l,r] <;> linarith
    · intro j hj hji
      have h := hsl' j (mem_filter.mpr ⟨mem_range.mpr hj,hji⟩)
      linarith
  have heq (t : ℝ) : multiplier x c i t = (1-c i*x i)+x i*t := by unfold multiplier; ring
  have hbmid := strict_branch_midpoint (1-c i*x i) (x i) U W l r hxi hW
    (by dsimp [l,r]; linarith) (by rw [← heq]; exact (hFE l (Or.inl rfl)).2.2.2.1)
    (by rw [← heq]; exact (hFE r (Or.inr rfl)).2.2.2.1)
    (hFE l (Or.inl rfl)).2.1 (hFE r (Or.inr rfl)).2.1
  rw [show (l+r)/2=c i by dsimp [l,r]; ring, ← heq,← heq,← heq] at hbmid
  have hm0 : multiplier x c i (c i)=1 := by simp [multiplier]
  rw [hm0,log_one,sub_zero, ← hbranch (c i) (by simpa)] at hbmid
  obtain ⟨t,ht,hbetter⟩ : ∃ t, (t=l ∨ t=r) ∧ charge n ((i:ℝ)+1) (c i) <
      localPrice U W t-log (multiplier x c i t) := by
    rcases lt_max_iff.mp hbmid with h | h
    · exact ⟨l,Or.inl rfl,h⟩
    · exact ⟨r,Or.inr rfl,h⟩
  obtain ⟨htt,htt',htr,hM,hpre⟩ := hFE t ht
  rw [← hbranch t htr] at hbetter
  refine ⟨fun j => x j/multiplier x c i t,Function.update c i t,
    (fun j hj => div_pos (hx j hj) hM),
    (fun a b hab => div_le_div_of_nonneg_right (ho hab) hM.le),?_ ,
    (affine_renormalization n i x c t hB hpre hT hM).1,?_⟩
  · intro j hj
    by_cases h : j=i
    · subst j
      rw [Function.update_self]
      exact ⟨htt,htt'.le⟩
    · rw [Function.update_of_ne h]
      exact hc j hj
  · rw [objective_update n i x c t hi hx hM]
    linarith

end
end FranklScalarNoLocalMax

#print axioms FranklScalarNoLocalMax.no_local_max
