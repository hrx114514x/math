import Suite.FKSHigh

namespace FKS
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]

/-- Loads from the indicated side of a star, with the center removed. -/
def starLoad (edges : E → Finset V) (y : E → ℝ) (center : V)
    (side : Finset E) (v : V) : ℝ :=
  if v = center then 0 else ∑ e ∈ side, incidence edges v e * y e

theorem starLoad_nonneg (edges : E → Finset V) (y : E → ℝ)
    (center : V) (side : Finset E) (hy : ∀ e, 0 ≤ y e) (v : V) :
    0 ≤ starLoad edges y center side v := by
  unfold starLoad
  split
  · exact le_rfl
  · exact Finset.sum_nonneg (fun e _ => by
      by_cases h : v ∈ edges e <;> simp [incidence,h,hy])

/-- Cross pairs have an intersection away from the center. The raw dot
product of the two loads therefore dominates the product of their masses. -/
theorem star_cross_load (edges : E → Finset V) (y : E → ℝ) (c : V)
    (s a : Finset E) (hy : ∀ e, 0 ≤ y e)
    (hcross : ∀ e ∈ s, ∀ f ∈ a, ∃ v ∈ edges e ∩ edges f, v ≠ c) :
    (∑ e ∈ s, y e) * (∑ f ∈ a, y f) ≤
      ∑ v, starLoad edges y c s v * starLoad edges y c a v := by
  let J (v : V) (e : E) : ℝ := if v = c then 0 else incidence edges v e * y e
  have hJ (side : Finset E) (v : V) : starLoad edges y c side v = ∑ e ∈ side, J v e := by
    by_cases h : v = c <;> simp [starLoad,J,h]
  rw [Finset.sum_mul]
  simp_rw [hJ, Finset.mul_sum]
  calc
    _ ≤ ∑ e ∈ s, ∑ f ∈ a, ∑ v, J v e * J v f := by
      apply Finset.sum_le_sum
      intro e he
      apply Finset.sum_le_sum
      intro f hf
      obtain ⟨v,hv,hvc⟩ := hcross e he f hf
      obtain ⟨hve,hvf⟩ := Finset.mem_inter.mp hv
      have hJ0 (w : V) (i : E) : 0 ≤ J w i := by
        by_cases h : w = c <;> by_cases h' : w ∈ edges i <;> simp [J,h,h',incidence,hy]
      have h := Finset.single_le_sum (s := (Finset.univ : Finset V))
        (f := fun v => J v e * J v f) (fun w _ => mul_nonneg (hJ0 w e) (hJ0 w f))
        (Finset.mem_univ v)
      simpa [J,hvc,incidence,hve,hvf] using h
    _ = ∑ e ∈ s, ∑ v, ∑ f ∈ a, J v e * J v f := by
      apply Finset.sum_congr rfl
      intro e _
      exact Finset.sum_comm
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro v _
      simp_rw [Finset.sum_mul]
      exact Finset.sum_comm (s := s) (t := a) (f := fun e f => J v e * J v f)

/-- Unnormalized Section 5 overlap bound, so it also covers zero mass. -/
theorem star_overlap_loss (edges : E → Finset V) (y : E → ℝ) (c : V)
    (s a : Finset E) (hy : ∀ e, 0 ≤ y e) (hs : Disjoint s a)
    (hpart : s ∪ a = Finset.univ)
    (hsc : ∀ e ∈ s, c ∈ edges e) (hac : ∀ f ∈ a, c ∉ edges f)
    (hcl : ∀ e f, (edges e ∩ edges f).Nonempty) :
    let Y := ∑ e, y e
    let w := ∑ f ∈ a, y f
    let A := ∑ v, (starLoad edges y c s v)^2
    let B := ∑ v, (starLoad edges y c a v)^2
    A+B-w^2 ≤ Moments edges y-Y^2 := by
  dsimp only
  let m := ∑ e ∈ s, y e
  let w := ∑ e ∈ a, y e
  let l := starLoad edges y c s
  let r := starLoad edges y c a
  have hsplit (v : V) : pointMass edges y v =
      (if v = c then m else 0)+l v+r v := by
    unfold pointMass
    rw [← hpart, Finset.sum_union hs]
    by_cases hv : v = c
    · subst v
      have h1 : (∑ e ∈ s, incidence edges c e * y e) = m := by
        exact Finset.sum_congr rfl (fun e he => by simp [incidence,hsc e he])
      have h2 : (∑ e ∈ a, incidence edges c e * y e) = 0 := by
        exact Finset.sum_eq_zero (fun e he => by simp [incidence,hac e he])
      simp [l,r,starLoad,h1,h2,if_pos rfl]
    · simp [l,r,starLoad,hv]
  have hmoment : Moments edges y =
      m^2+(∑ v, (l v)^2)+(∑ v, (r v)^2)+2*(∑ v, l v*r v) := by
    unfold Moments
    simp_rw [hsplit]
    have heq (v : V) : ((if v = c then m else 0)+l v+r v)^2 =
        (if v = c then m^2 else 0)+(l v)^2+(r v)^2+2*(l v*r v) := by
      by_cases h : v = c
      · simp [h,l,r,starLoad]
      · simp [h]; ring
    simp_rw [heq, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp
  have hmass : (∑ e, y e) = m+w := by
    rw [← hpart,Finset.sum_union hs]
  have hcross : m*w ≤ ∑ v, l v*r v :=
    star_cross_load edges y c s a hy (by
      intro e he f hf
      obtain ⟨v,hv⟩ := hcl e f
      exact ⟨v,hv,fun h => hac f hf (h ▸ (Finset.mem_inter.mp hv).2)⟩)
  change (∑ v, (l v)^2) + (∑ v, (r v)^2) - w^2 ≤ _
  rw [hmoment,hmass]
  nlinarith only [hcross]

/-- Distinct two-edge leaves contribute their own squared masses; every
center-avoiding edge also contributes at each of those same leaves. -/
theorem star_leaf_loads (edges : E → Finset V) (y : E → ℝ) (c : V)
    (s a two : Finset E) (leaf : E → V) (hy : ∀ e, 0 ≤ y e)
    (hts : two ⊆ s) (hinj : Set.InjOn leaf (two : Set E))
    (ht : ∀ e ∈ two, leaf e ≠ c ∧ leaf e ∈ edges e)
    (ha : ∀ f ∈ a, ∀ e ∈ two, leaf e ∈ edges f) :
    let w := ∑ f ∈ a, y f
    (∑ e ∈ two, (y e)^2) ≤ ∑ v, (starLoad edges y c s v)^2 ∧
      (two.card : ℝ)*w^2 ≤ ∑ v, (starLoad edges y c a v)^2 := by
  dsimp only
  let w := ∑ f ∈ a, y f
  have H (side : Finset E) (e : E) (he : e ∈ two) :
      starLoad edges y c side (leaf e) =
        ∑ f ∈ side, incidence edges (leaf e) f * y f :=
    if_neg (ht e he).1
  constructor
  · have h0 (e : E) (he : e ∈ two) : (y e)^2 ≤ (starLoad edges y c s (leaf e))^2 := by
      apply (sq_le_sq₀ (hy e) (starLoad_nonneg edges y c s hy (leaf e))).mpr
      rw [H s e he]
      have h := Finset.single_le_sum
        (s := s) (f := fun f => incidence edges (leaf e) f * y f)
        (fun f _ => by by_cases hm : leaf e ∈ edges f <;> simp [incidence,hm,hy]) (hts he)
      simpa [incidence,(ht e he).2] using h
    calc
      _ ≤ ∑ e ∈ two, (starLoad edges y c s (leaf e))^2 := Finset.sum_le_sum h0
      _ = ∑ v ∈ two.image leaf, (starLoad edges y c s v)^2 :=
        (Finset.sum_image (f := fun v => (starLoad edges y c s v)^2)
          (fun _ h₁ _ h₂ => hinj h₁ h₂)).symm
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _)
  · have h0 (e : E) (he : e ∈ two) : starLoad edges y c a (leaf e) = w := by
      rw [H a e he]
      exact Finset.sum_congr rfl (fun f hf => by simp [incidence,ha f hf e he])
    calc
      _ = ∑ e ∈ two, w^2 := by simp [w,nsmul_eq_mul]
      _ = ∑ e ∈ two, (starLoad edges y c a (leaf e))^2 :=
        Finset.sum_congr rfl (fun e he => by rw [h0 e he])
      _ = ∑ v ∈ two.image leaf, (starLoad edges y c a v)^2 :=
        (Finset.sum_image (f := fun v => (starLoad edges y c a v)^2)
          (fun _ h₁ _ h₂ => hinj h₁ h₂)).symm
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _)

/-- Cauchy--Schwarz turns the sum of the individual two-edge leaf
squares into the equal-load bound. -/
theorem star_leaf_square_average (two : Finset E) (y : E → ℝ)
    (h : two.Nonempty) :
    (∑ e ∈ two, y e)^2 / (two.card : ℝ) ≤ ∑ e ∈ two, (y e)^2 := by
  have hc : 0 < (two.card : ℝ) := by exact_mod_cast (Finset.card_pos.mpr h)
  have hh := Finset.sum_mul_sq_le_sq_mul_sq two (fun _ : E => (1:ℝ)) y
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hh
  apply (div_le_iff₀ hc).mpr
  simpa [mul_comm] using hh

#print axioms star_overlap_loss
#print axioms star_leaf_loads
end
end FKS
