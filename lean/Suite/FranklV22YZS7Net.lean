import Suite.FranklV22YZExteriorGram
namespace FranklV22YZS7Net
open Real
noncomputable def d₁ (s : ℝ) := (1-s^2)/(1+s^2)
noncomputable def d₂ (s : ℝ) := 2*s/(1+s^2)

theorem unit_dir (s : ℝ) : d₁ s^2+d₂ s^2=1 := by
  unfold d₁ d₂
  have H : 1+s^2 ≠ 0 := by positivity
  field_simp
  ring
theorem inner_dir (s t : ℝ) :
    d₁ s*d₁ t+d₂ s*d₂ t=1-2*(s-t)^2/((1+s^2)*(1+t^2)) := by
  unfold d₁ d₂
  have H : 1+s^2 ≠ 0 := by positivity
  have J : 1+t^2 ≠ 0 := by positivity
  field_simp
  ring
theorem source_direction_covered (s t : ℝ) (h : |s-t|≤1/160) :
    1-1/(2*80^2 : ℝ) ≤ d₁ s*d₁ t+d₂ s*d₂ t := by
  rw [inner_dir]
  have H : 1 ≤ (1+s^2)*(1+t^2) := by nlinarith [sq_nonneg s,sq_nonneg t,mul_nonneg (sq_nonneg s) (sq_nonneg t)]
  have J : (s-t)^2 ≤ (1/160:ℝ)^2 := by
    rw [abs_le] at h
    nlinarith [mul_nonneg (sub_nonneg.mpr h.2) (sub_nonneg.mpr h.1)]
  have V : 2*(s-t)^2/((1+s^2)*(1+t^2)) ≤ 1/(2*80^2 : ℝ) := by
    apply (div_le_iff₀ (by linarith : 0 < (1+s^2)*(1+t^2))).2
    nlinarith only [J,H]
  linarith
theorem source_parameter (u v : ℝ) (hu : 0≤u) (hv : 0≤v) (h : 0<u^2+v^2) :
    ∃ s ∈ Set.Icc (0:ℝ) 1,
      u=sqrt (u^2+v^2)*d₁ s ∧ v=sqrt (u^2+v^2)*d₂ s := by
  let r := sqrt (u^2+v^2)
  have R : r^2=u^2+v^2 := sq_sqrt h.le
  have R0 : 0<r := sqrt_pos.2 h
  have E : v≤r := by
    by_contra! C
    nlinarith [mul_pos (sub_pos.2 C) (show 0<v+r by linarith)]
  have P : 0<r+u := by positivity
  refine ⟨v/(r+u), ⟨div_nonneg hv P.le, (div_le_one P).2 (by linarith)⟩, ?_, ?_⟩
  · unfold d₁
    change u=r*((1-(v/(r+u))^2)/(1+(v/(r+u))^2))
    have N : 1+(v/(r+u))^2 ≠ 0 := by positivity
    have Q : r+u ≠ 0 := P.ne'
    field_simp
    linear_combination -(u+r)*R
  · unfold d₂
    change v=r*(2*(v/(r+u))/(1+(v/(r+u))^2))
    have N : 1+(v/(r+u))^2 ≠ 0 := by positivity
    have Q : r+u ≠ 0 := P.ne'
    field_simp
    linear_combination -v*(r+u)*R
theorem given_nearby_ray (u v : ℝ) (hu : 0≤u) (hv : 0≤v)
    (s t : ℝ) (hs : |s-t|≤1/160)
    (hn : u=sqrt (u^2+v^2)*d₁ s ∧ v=sqrt (u^2+v^2)*d₂ s) :
    (1-1/(80^2 : ℝ))*(u^2+v^2) ≤ (d₁ t*u+d₂ t*v)^2 := by
  let R := sqrt (u^2+v^2)
  have hn₀ : 0 ≤ R := sqrt_nonneg _
  have hR : R^2=u^2+v^2 := sq_sqrt (by positivity)
  have H := source_direction_covered s t hs
  have K : (1-1/(2*80^2 : ℝ))*R≤d₁ t*u+d₂ t*v := by
    have E : d₁ t*u+d₂ t*v=(d₁ s*d₁ t+d₂ s*d₂ t)*R := by
      have P : u = R*d₁ s := hn.1
      have Q : v = R*d₂ s := hn.2
      calc
        _ = d₁ t*(R*d₁ s)+d₂ t*(R*d₂ s) := congrArg₂ (· + ·) (congrArg (d₁ t * ·) P) (congrArg (d₂ t * ·) Q)
        _ = _ := by ring
    rw [E]
    exact mul_le_mul_of_nonneg_right H hn₀
  have U : 0 ≤ (1-1/(2*80^2 : ℝ))*R := mul_nonneg (by norm_num) hn₀
  have V := mul_self_le_mul_self U K
  rw [←hR]
  nlinarith only [V, sq_nonneg R]
theorem near_original_grid (s : ℝ) (hs : s ∈ Set.Icc (0:ℝ) 1) :
    ∃ j : ℕ, j≤80 ∧ |s-(j:ℝ)/80|≤1/160 := by
  let y := 80*s+1/2
  have hy : 0≤y := by unfold y; linarith [hs.1]
  let j := ⌊y⌋₊
  have A : (j:ℝ)≤y := Nat.floor_le hy
  have B : y<(j:ℝ)+1 := Nat.lt_floor_add_one y
  have C : j<81 := (Nat.floor_lt hy).2 (by unfold y; norm_num; linarith [hs.2])
  refine ⟨j, Nat.lt_succ_iff.1 C, abs_le.2 ⟨?_,?_⟩⟩ <;> dsimp [y] at A B <;> linarith

theorem original_rational_rays_cover (u v : ℝ) (hu : 0≤u) (hv : 0≤v) :
    ∃ j : ℕ, j≤80 ∧ (1-1/(80^2 : ℝ))*(u^2+v^2) ≤
      (d₁ ((j:ℝ)/80)*u+d₂ ((j:ℝ)/80)*v)^2 := by
  rcases eq_or_lt_of_le (show 0≤u^2+v^2 by positivity) with H|H
  · exact ⟨0, by decide, by rw [←H]; simp; positivity⟩
  · obtain ⟨s, hs, h⟩ := source_parameter u v hu hv H
    obtain ⟨j,hj,hnear⟩ := near_original_grid s hs
    exact ⟨j,hj,given_nearby_ray u v hu hv s ((j:ℝ)/80) hnear h⟩
#print axioms original_rational_rays_cover
end FranklV22YZS7Net
