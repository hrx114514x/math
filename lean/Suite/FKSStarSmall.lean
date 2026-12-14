import Suite.FKSFourLeaf

namespace FKS
noncomputable section
set_option maxHeartbeats 500000

private def starCenterCap (u : ℝ) : ℝ := (9/14)*(2/3-u)

def starSmallValue (u v w θ : ℝ) (useB : Bool) : ℝ :=
  2*u/3+(13/21-(25/126)*u)*(v+w)-1/3 + w^2 - 2*θ*(u+v)*w -
    (1-θ^2)*(if useB then 2*w^2 else u^2/3)

private theorem star_convex_quad (a b c x l r M : ℝ)
    (ha : 0 ≤ a) (hl : l ≤ x) (hr : x ≤ r) (h : l < r)
    (h₁ : a*l^2+b*l+c ≤ M) (h₂ : a*r^2+b*r+c ≤ M) :
    a*x^2+b*x+c ≤ M := by
  apply (mul_le_mul_right (sub_pos.mpr h)).mp
  have hp := mul_nonneg (mul_nonneg (sub_nonneg.mpr h.le) ha)
    (mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hr))
  have h1 := mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr hr)
  have h2 := mul_le_mul_of_nonneg_left h₂ (sub_nonneg.mpr hl)
  nlinarith only [h1,h2,hp]

private theorem star_small_useCap (u v w θ : ℝ) (useB : Bool)
    (hv : 0 ≤ v) (hvu : v ≤ starCenterCap u) {M : ℝ}
    (h₀ : starSmallValue u 0 w θ useB ≤ M)
    (hU : starSmallValue u (starCenterCap u) w θ useB ≤ M) :
    starSmallValue u v w θ useB ≤ M := by
  by_cases h : 0 ≤ 13/21-(25/126)*u-2*θ*w
  · have H := mul_le_mul_of_nonneg_left hvu h
    unfold starSmallValue at hU ⊢
    nlinarith only [H,hU]
  · have H := mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge h) hv
    unfold starSmallValue at h₀ ⊢
    nlinarith only [H,h₀]

private theorem star_small_w (u v θ lo hi : ℝ) (useB : Bool)
    (hfit : if useB then 0 ≤ 2*θ^2-1 else True)
    (w : ℝ) (hlo : lo ≤ w) (hhi : w ≤ hi) (hb : lo < hi) {M : ℝ}
    (h₁ : starSmallValue u v lo θ useB ≤ M)
    (h₂ : starSmallValue u v hi θ useB ≤ M) :
    starSmallValue u v w θ useB ≤ M := by
  cases useB
  · let b := 13/21-(25/126)*u-2*θ*(u+v)
    let c := 2*u/3+(13/21-(25/126)*u)*v-1/3-(1-θ^2)*(u^2/3)
    have ht (x : ℝ) : starSmallValue u v x θ false = 1*x^2+b*x+c := by
      simp [starSmallValue,b,c]
      ring
    rw [ht] at h₁ h₂ ⊢
    exact star_convex_quad _ _ _ _ _ _ _ zero_le_one hlo hhi hb h₁ h₂
  · simp only [if_true] at hfit
    let b := 13/21-(25/126)*u-2*θ*(u+v)
    let c := 2*u/3+(13/21-(25/126)*u)*v-1/3
    have ht (x : ℝ) : starSmallValue u v x θ true = (2*θ^2-1)*x^2+b*x+c := by
      simp [starSmallValue,b,c]
      ring
    rw [ht] at h₁ h₂ ⊢
    exact star_convex_quad _ _ _ _ _ _ _ hfit hlo hhi hb h₁ h₂

private theorem star_small_case_0_0 (u : ℝ) (hu : 0 ≤ u) (hu₁ : u ≤ 2/3) :
    starSmallValue u 0 0 (12/25) false ≤ -(1:ℝ)/1000 := by
  have H : starSmallValue u 0 0 (12/25) false =
      (-(481/1875))*u^2+(2/3)*u+(-(1/3)) := by simp [starSmallValue,starCenterCap] <;> ring
  rw [H]
  have HP : 0 ≤ (2/3-u)*((-(481/1875))*(u+2/3)+(2/3)) := by
    exact mul_nonneg (sub_nonneg.mpr hu₁) (by linarith only [hu₁])
  nlinarith only [HP]

private theorem star_small_case_0_1 (u : ℝ) (hu : 0 ≤ u) (hu₁ : u ≤ 2/3) :
    starSmallValue u (starCenterCap u) 0 (12/25) false ≤ -(1:ℝ)/1000 := by
  have H : starSmallValue u (starCenterCap u) 0 (12/25) false =
      (-(47401/367500))*u^2+(9/49)*u+(-(10/147)) := by simp [starSmallValue,starCenterCap] <;> ring
  rw [H]
  have HP : 0 ≤ (2/3-u)*((-(47401/367500))*(u+2/3)+(9/49)) := by
    exact mul_nonneg (sub_nonneg.mpr hu₁) (by linarith only [hu₁])
  nlinarith only [HP]

private theorem star_small_case_0_2 (u : ℝ) (hu : 0 ≤ u) (hu₁ : u ≤ 2/3) :
    starSmallValue u 0 (3/25) (12/25) false ≤ -(1:ℝ)/1000 := by
  have H : starSmallValue u 0 (3/25) (12/25) false =
      (-(481/1875))*u^2+(4617/8750)*u+(-(3211/13125)) := by simp [starSmallValue,starCenterCap] <;> ring
  rw [H]
  have HP : 0 ≤ (2/3-u)*((-(481/1875))*(u+2/3)+(4617/8750)) := by
    exact mul_nonneg (sub_nonneg.mpr hu₁) (by linarith only [hu₁])
  nlinarith only [HP]

private theorem star_small_case_0_3 (u : ℝ) (hu : 0 ≤ u) (hu₁ : u ≤ 2/3) :
    starSmallValue u (starCenterCap u) (3/25) (12/25) false ≤ -(1:ℝ)/1000 := by
  have H : starSmallValue u (starCenterCap u) (3/25) (12/25) false =
      (-(47401/367500))*u^2+(4363/36750)*u+(-(2638/91875)) := by simp [starSmallValue,starCenterCap] <;> ring
  rw [H]
  have HP : 0 ≤ (-(-(47401/367500)))*(u-(21815/47401))^2 := by positivity
  nlinarith only [HP]

private theorem star_small_case_1_0 (u : ℝ) (hu : 0 ≤ u) (hu₁ : u ≤ 2/3) :
    starSmallValue u 0 (3/25) (7/10) false ≤ -(1:ℝ)/1000 := by
  have H : starSmallValue u 0 (3/25) (7/10) false =
      (-(17/100))*u^2+(831/1750)*u+(-(3211/13125)) := by simp [starSmallValue,starCenterCap] <;> ring
  rw [H]
  have HP : 0 ≤ (2/3-u)*((-(17/100))*(u+2/3)+(831/1750)) := by
    exact mul_nonneg (sub_nonneg.mpr hu₁) (by linarith only [hu₁])
  nlinarith only [HP]

private theorem star_small_case_1_1 (u : ℝ) (hu : 0 ≤ u) (hu₁ : u ≤ 2/3) :
    starSmallValue u (starCenterCap u) (3/25) (7/10) false ≤ -(1:ℝ)/1000 := by
  have H : starSmallValue u (starCenterCap u) (3/25) (7/10) false =
      (-(52/1225))*u^2+(367/3675)*u+(-(4717/91875)) := by simp [starSmallValue,starCenterCap] <;> ring
  rw [H]
  have HP : 0 ≤ (2/3-u)*((-(52/1225))*(u+2/3)+(367/3675)) := by
    exact mul_nonneg (sub_nonneg.mpr hu₁) (by linarith only [hu₁])
  nlinarith only [HP]

private theorem star_small_case_1_2 (u : ℝ) (hu : 0 ≤ u) (hu₁ : u ≤ 2/3) :
    starSmallValue u 0 (6/25) (7/10) false ≤ -(1:ℝ)/1000 := by
  have H : starSmallValue u 0 (6/25) (7/10) false =
      (-(17/100))*u^2+(743/2625)*u+(-(1669/13125)) := by simp [starSmallValue,starCenterCap] <;> ring
  rw [H]
  have HP : 0 ≤ (2/3-u)*((-(17/100))*(u+2/3)+(743/2625)) := by
    exact mul_nonneg (sub_nonneg.mpr hu₁) (by linarith only [hu₁])
  nlinarith only [HP]

private theorem star_small_case_1_3 (u : ℝ) (hu : 0 ≤ u) (hu₁ : u ≤ 2/3) :
    starSmallValue u (starCenterCap u) (6/25) (7/10) false ≤ -(1:ℝ)/1000 := by
  have H : starSmallValue u (starCenterCap u) (6/25) (7/10) false =
      (-(52/1225))*u^2+(59/3675)*u+(-(538/91875)) := by simp [starSmallValue,starCenterCap] <;> ring
  rw [H]
  have HP : 0 ≤ (-(-(52/1225)))*(u-(59/312))^2 := by positivity
  nlinarith only [HP]

private theorem star_small_case_2_0 (u : ℝ) (hu : 0 ≤ u) (hu₁ : u ≤ 2/3) :
    starSmallValue u 0 (6/25) (19/25) true ≤ -(1:ℝ)/1000 := by
  have H : starSmallValue u 0 (6/25) (19/25) true =
      0*u^2+(3337/13125)*u+(-(1442293/8203125)) := by simp [starSmallValue,starCenterCap] <;> ring
  rw [H]
  exact star_convex_quad 0 (3337/13125) (-(1442293/8203125)) u 0 (2/3) _
    (by norm_num) hu hu₁ (by norm_num) (by norm_num) (by norm_num)

private theorem star_small_case_2_1 (u : ℝ) (hu : 0 ≤ u) (hu₁ : u ≤ 2/3) :
    starSmallValue u (starCenterCap u) (6/25) (19/25) true ≤ -(1:ℝ)/1000 := by
  have H : starSmallValue u (starCenterCap u) (6/25) (19/25) true =
      (25/196)*u^2+(106/18375)*u+(-(3839176/57421875)) := by simp [starSmallValue,starCenterCap] <;> ring
  rw [H]
  exact star_convex_quad (25/196) (106/18375) (-(3839176/57421875)) u 0 (2/3) _
    (by norm_num) hu hu₁ (by norm_num) (by norm_num) (by norm_num)

private theorem star_small_case_2_2 (u : ℝ) (hu : 0 ≤ u) (hu₁ : u ≤ 2/3) :
    starSmallValue u 0 (3/7) (19/25) true ≤ -(1:ℝ)/1000 := by
  have H : starSmallValue u 0 (3/7) (19/25) true =
      0*u^2+(-(171/2450))*u+(-(3631/91875)) := by simp [starSmallValue,starCenterCap] <;> ring
  rw [H]
  exact star_convex_quad 0 (-(171/2450)) (-(3631/91875)) u 0 (2/3) _
    (by norm_num) hu hu₁ (by norm_num) (by norm_num) (by norm_num)

private theorem star_small_case_2_3 (u : ℝ) (hu : 0 ≤ u) (hu₁ : u ≤ 2/3) :
    starSmallValue u (starCenterCap u) (3/7) (19/25) true ≤ -(1:ℝ)/1000 := by
  have H : starSmallValue u (starCenterCap u) (3/7) (19/25) true =
      (25/196)*u^2+(-(197/1470))*u+(-(4906/91875)) := by simp [starSmallValue,starCenterCap] <;> ring
  rw [H]
  exact star_convex_quad (25/196) (-(197/1470)) (-(4906/91875)) u 0 (2/3) _
    (by norm_num) hu hu₁ (by norm_num) (by norm_num) (by norm_num)

/-- The actual real-variable table for the two- or three-leaf case.
This is a statement about all admissible real weights, not grid sampling. -/
theorem small_star_rows (u v w : ℝ) (hu : 0 ≤ u) (hu₁ : u ≤ 2/3)
    (hv : 0 ≤ v) (hv₁ : v ≤ (9/14)*(2/3-u)) (hw : 0 ≤ w) (hw₁ : w ≤ 3/7) :
    (w ≤ 3/25 ∧ starSmallValue u v w (12/25) false ≤ -1/1000) ∨
    (3/25 ≤ w ∧ w ≤ 6/25 ∧ starSmallValue u v w (7/10) false ≤ -1/1000) ∨
    (6/25 ≤ w ∧ starSmallValue u v w (19/25) true ≤ -1/1000) := by
  by_cases H : w ≤ 3/25
  · exact Or.inl ⟨H, star_small_useCap u v w (12/25) false hv hv₁
      (star_small_w u 0 (12/25) 0 (3/25) false trivial w hw H (by norm_num)
        (star_small_case_0_0 u hu hu₁) (star_small_case_0_2 u hu hu₁))
      (star_small_w u (starCenterCap u) (12/25) 0 (3/25) false trivial w hw H (by norm_num)
        (star_small_case_0_1 u hu hu₁) (star_small_case_0_3 u hu hu₁))⟩
  · by_cases J : w ≤ 6/25
    · exact Or.inr (Or.inl ⟨le_of_not_ge H,J, star_small_useCap u v w (7/10) false hv hv₁
        (star_small_w u 0 (7/10) (3/25) (6/25) false trivial w (le_of_not_ge H) J (by norm_num)
          (star_small_case_1_0 u hu hu₁) (star_small_case_1_2 u hu hu₁))
        (star_small_w u (starCenterCap u) (7/10) (3/25) (6/25) false trivial w (le_of_not_ge H) J (by norm_num)
          (star_small_case_1_1 u hu hu₁) (star_small_case_1_3 u hu hu₁))⟩)
    · exact Or.inr (Or.inr ⟨le_of_not_ge J, star_small_useCap u v w (19/25) true hv hv₁
        (star_small_w u 0 (19/25) (6/25) (3/7) true (by norm_num) w (le_of_not_ge J) hw₁ (by norm_num)
          (star_small_case_2_0 u hu hu₁) (star_small_case_2_2 u hu hu₁))
        (star_small_w u (starCenterCap u) (19/25) (6/25) (3/7) true (by norm_num) w (le_of_not_ge J) hw₁ (by norm_num)
          (star_small_case_2_1 u hu hu₁) (star_small_case_2_3 u hu hu₁))⟩)

def oneLeafValue (u x y h : ℝ) : ℝ :=
  2*u/3+(13/21-(25/126)*u)*(x+y+h)-1/3-(u+h)^2-2*x*y

private theorem one_leaf_corner_x (u x y h B : ℝ) {M : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x ≤ B)
    (ha : oneLeafValue u 0 y h ≤ M) (hb : oneLeafValue u B y h ≤ M) :
    oneLeafValue u x y h ≤ M := by
  by_cases H : 0 ≤ 13/21-(25/126)*u-2*y
  · have H' := mul_le_mul_of_nonneg_left hx1 H
    unfold oneLeafValue at hb ⊢
    nlinarith only [H',hb]
  · have H' := mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge H) hx0
    unfold oneLeafValue at ha ⊢
    nlinarith only [H',ha]

private theorem one_leaf_swap (u x y h : ℝ) :
    oneLeafValue u x y h = oneLeafValue u y x h := by unfold oneLeafValue; ring

/-- Section 5's one-leaf estimate, uniformly in all real masses. The
hypothesis is the manuscript's point-load overlap inequality. -/
theorem one_leaf_star_numerical (u x y h B : ℝ)
    (hu : 0 ≤ u) (hu' : u ≤ 2/3) (hh : 0 ≤ h)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hx' : x ≤ (9/14)*(2/3-u)-h)
    (hy' : y ≤ (9/14)*(2/3-u)-h)
    (hB : B ≤ oneLeafValue u x y h) : B ≤ 0 := by
  let cap := (9/14)*(2/3-u)
  let t := cap-h
  have ht : 0 ≤ t := hx.trans hx'
  have hu_h : u^2 ≤ (u+h)^2 := (sq_le_sq₀ hu (by linarith)).mpr (by linarith)
  have H : 0 ≤ 13/21-(25/126)*u := by linarith only [hu']
  have hcorner (v : ℝ) (hv : v ≤ t) : oneLeafValue u v 0 h ≤ 0 := by
    have hv : v+h ≤ cap := by dsimp [t] at hv; linarith
    have H1 := mul_le_mul_of_nonneg_left hv H
    have H2 : 2*u/3+(13/21-(25/126)*u)*cap-1/3-u^2 < 0 := by
      dsimp [cap]
      nlinarith only [sq_nonneg (u-2/19)]
    unfold oneLeafValue
    nlinarith only [H1,H2,hu_h]
  have hcorner2 : oneLeafValue u t t h ≤ 0 := by
    have HH : oneLeafValue u t t h =
        (25*u-42)*(169*u+318)/190512-3*(h+(551*u-138)/756)^2 := by
      unfold oneLeafValue t cap
      ring
    rw [HH]
    have hp := mul_nonpos_of_nonpos_of_nonneg (show 25*u-42 ≤ 0 by linarith)
      (show 0 ≤ 169*u+318 by linarith)
    nlinarith only [hp,sq_nonneg (h+(551*u-138)/756)]
  have h₁ : oneLeafValue u 0 y h ≤ 0 := by rw [one_leaf_swap]; exact hcorner y hy'
  have h₂ : oneLeafValue u t y h ≤ 0 := by
    rw [one_leaf_swap]
    apply one_leaf_corner_x _ _ _ _ t hy hy'
    · rw [one_leaf_swap]
      exact hcorner t le_rfl
    · exact hcorner2
  exact hB.trans (one_leaf_corner_x u x y h t hx hx' h₁ h₂)

#print axioms one_leaf_star_numerical
#print axioms small_star_rows
end
end FKS
