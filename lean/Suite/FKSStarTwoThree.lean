import Suite.FKSStarCost
import Suite.FKSStarSmall

namespace FKS
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 500000
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]

/-- Square completion for load vectors away from the pivot center. -/
theorem star_square_complete (a b : V → ℝ) (θ : ℝ) :
    (1-θ^2)*(∑ z, (a z)^2)+2*θ*(∑ z, a z*b z) ≤
      (∑ z, (a z)^2)+(∑ z, (b z)^2) := by
  have H : (0 : ℝ) ≤ ∑ z, (θ*a z-b z)^2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  calc
    _ ≤ (1-θ^2)*(∑ z, (a z)^2)+2*θ*(∑ z, a z*b z) +
        ∑ z, (θ*a z-b z)^2 := le_add_of_nonneg_right H
    _ = _ := by
      simp_rw [Finset.mul_sum,← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro z _
      ring

/-- The entire mixed-star clique estimate at exactly two or three leaves.
This conclusion is about the original finite incidence and capacity data. -/
theorem mixed_star_two_three (edges : E → Finset V) (x : E → ℝ) (c : V)
    (two large avoid : Finset E) (leaf : E → V)
    (hx : Feasible edges x) (hcl : ∀ e f, (edges e ∩ edges f).Nonempty)
    (hpart : two ∪ large ∪ avoid = Finset.univ)
    (h₂ : ∀ e ∈ two, (edges e).card = 2 ∧ ({c,leaf e} : Finset V) = edges e)
    (h₃ : ∀ e ∈ large, 3 ≤ (edges e).card ∧ c ∈ edges e)
    (ha : ∀ e ∈ avoid, 3 ≤ (edges e).card ∧ c ∉ edges e)
    (hinj : Set.InjOn leaf (two : Set E)) (ht₁ : 2 ≤ two.card) (ht₂ : two.card ≤ 3) :
    cliqueCost edges x ≤ (1-(∑ e, edgeMass edges x e))/3-1/1000 := by
  let y := edgeMass edges x
  let u := ∑ e ∈ two, y e
  let v := ∑ e ∈ large, y e
  let w := ∑ e ∈ avoid, y e
  let a := starLoad edges y c (two ∪ large)
  let b := starLoad edges y c avoid
  let A := ∑ z, (a z)^2
  let B := ∑ z, (b z)^2
  let C := ∑ z, a z*b z
  let t : ℝ := two.card
  let G := cliqueCost edges x-(1-(∑ e, y e))/3
  have ht0 : two.Nonempty := Finset.card_pos.mp (by omega)
  have Ht : (2:ℝ) ≤ t := by change (2:ℝ) ≤ (two.card : ℝ); exact_mod_cast ht₁
  have Ht' : t ≤ 3 := by change (two.card : ℝ) ≤ (3:ℝ); exact_mod_cast ht₂
  have hCenter (e : E) (he : e ∈ two) : (edges e).card = 2 ∧ c ∈ edges e := by
    refine ⟨(h₂ e he).1,?_⟩
    rw [← (h₂ e he).2]
    simp
  have ht (e : E) (he : e ∈ two) : leaf e ≠ c ∧ leaf e ∈ edges e := by
    rw [← (h₂ e he).2]
    refine ⟨?_,by simp⟩
    intro H
    have h := (h₂ e he).1
    rw [← (h₂ e he).2,H] at h
    simp at h
  have hs (e : E) (he : e ∈ two ∪ large) : c ∈ edges e := by
    rcases Finset.mem_union.mp he with he | he
    · exact (hCenter e he).2
    · exact (h₃ e he).2
  have hdis₁ : Disjoint two large := Finset.disjoint_left.mpr (fun e he hf => by
    have a := (h₂ e he).1
    have b := (h₃ e hf).1
    omega)
  have hdis₂ : Disjoint (two ∪ large) avoid := Finset.disjoint_left.mpr (fun e he hf => (ha e hf).2 (hs e he))
  have cover (e : E) (he : e ∈ avoid) (f : E) (hf : f ∈ two) : leaf f ∈ edges e := by
    obtain ⟨z,hz⟩ := hcl e f
    obtain ⟨h1,h2⟩ := Finset.mem_inter.mp hz
    rw [← (h₂ f hf).2] at h2
    have hc : z = c ∨ z = leaf f := by simpa using h2
    rcases hc with (rfl | rfl)
    · exact ((ha e he).2 h1).elim
    · exact h1
  have hy (e : E) : 0 ≤ y e := by
    have hn : 1 ≤ (edges e).card := Finset.card_pos.mpr (by
      obtain ⟨p,hp⟩ := hcl e e
      exact ⟨p,(Finset.mem_inter.mp hp).1⟩)
    exact mul_nonneg (star_discount_nonneg hn) (hx.1 e)
  have hc := star_center_capacity edges x hx c two large hdis₁ hCenter h₃
  change 0 ≤ u ∧ u ≤ 2/3 ∧ 0 ≤ v ∧ v ≤ (9/14)*(2/3-u) at hc
  obtain ⟨hu,hu',hv,hv'⟩ := hc
  have hw : 0 ≤ w := Finset.sum_nonneg (fun e _ => hy e)
  have hj : max 3 two.card = 3 := max_eq_left ht₂
  have hw' : w ≤ 3/7 := by
    have hh := star_leaf_capacity edges x hx two avoid leaf ht0
      (Finset.disjoint_left.mpr (fun e he hf => (Finset.disjoint_left.mp hdis₂)
        (Finset.mem_union_left _ he) hf))
      (fun e he => ⟨(h₂ e he).1,(ht e he).2⟩) hinj (fun e he => ⟨(ha e he).1, cover e he⟩)
    change w ≤ discount (max 3 two.card)*(1-3*u/(2*t)) at hh
    rw [hj] at hh
    have H : 0 ≤ 3*u/(2*t) := div_nonneg (by linarith) (by linarith)
    norm_num [discount,rankFactor] at hh
    linarith only [hh,H]
  have hAB : (∑ e ∈ two, (y e)^2) ≤ A ∧ t*w^2 ≤ B :=
    star_leaf_loads edges y c (two ∪ large) avoid two leaf hy
      Finset.subset_union_left hinj ht cover
  have hA : u^2/3 ≤ A := by
    have hT0 : 0 < t := by linarith
    have H : u^2/3 ≤ u^2/t := by
      apply (div_le_div_iff₀ (by norm_num) hT0).mpr
      exact mul_le_mul_of_nonneg_left Ht' (sq_nonneg u)
    exact H.trans ((star_leaf_square_average two y ht0).trans hAB.1)
  have hB : 2*w^2 ≤ B := (mul_le_mul_of_nonneg_right Ht (sq_nonneg w)).trans hAB.2
  have hC : (u+v)*w ≤ C := by
    have H := star_cross_load edges y c (two ∪ large) avoid hy (by
      intro e he f hf
      obtain ⟨z,hz⟩ := hcl e f
      exact ⟨z,hz,fun h => (ha f hf).2 (h ▸ (Finset.mem_inter.mp hz).2)⟩)
    rw [Finset.sum_union hdis₁] at H
    exact H
  have hCost := mixed_star_cost edges x c two large avoid leaf hx hcl hpart h₂ h₃ ha hinj
  change G ≤ 2*u/3+(13/21-(25/126)*u)*v+
    (1/3+starSurcharge ((max 3 two.card : ℕ):ℝ)-rankCredit (max 3 two.card)*u)*w-1/3-A-B+w^2 at hCost
  rw [hj,rankCredit_values.2.1] at hCost
  norm_num [starSurcharge] at hCost
  have hSmall (θ : ℝ) (hθ : 0 ≤ θ) (hθ' : θ ≤ 1) (useB : Bool) :
      G ≤ starSmallValue u v w θ useB := by
    have hT : 0 ≤ 1-θ^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hθ') (show 0 ≤ 1+θ by linarith)]
    have H := mul_le_mul_of_nonneg_left hC (show 0 ≤ 2*θ by linarith)
    cases useB
    · have hh := star_square_complete a b θ
      have hh' := mul_le_mul_of_nonneg_left hA hT
      change (1-θ^2)*A+2*θ*C ≤ A+B at hh
      simp [starSmallValue]
      nlinarith only [hh,hh',H,hCost]
    · have hh := star_square_complete b a θ
      have hh' := mul_le_mul_of_nonneg_left hB hT
      simp_rw [mul_comm (b _) (a _)] at hh
      change (1-θ^2)*B+2*θ*C ≤ B+A at hh
      simp [starSmallValue]
      nlinarith only [hh,hh',H,hCost]
  have H : G ≤ -(1:ℝ)/1000 := by
    rcases small_star_rows u v w hu hu' hv hv' hw hw' with h | h | h
    · exact (hSmall (12/25) (by norm_num) (by norm_num) false).trans h.2
    · exact (hSmall (7/10) (by norm_num) (by norm_num) false).trans h.2.2
    · exact (hSmall (19/25) (by norm_num) (by norm_num) true).trans h.2
  dsimp [G,y] at H
  linarith only [H]

#print axioms mixed_star_two_three
end
end FKS
