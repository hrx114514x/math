import Suite.FranklV22YZExteriorEntropyPolynomial

namespace FranklV22YZExteriorEntropyPoly
open Set Real

theorem H_nonneg (N : ℕ) {x : ℝ} (X : x∈Icc (0:ℝ) 1) : 0≤H N x := by
  have Z : (0:ℝ)∈Icc (0:ℝ) 1 := by norm_num
  have O : (1:ℝ)∈Icc (0:ℝ) 1 := by norm_num
  have S := (H_concave N).2 Z O (sub_nonneg.mpr X.2) X.1 (by ring)
  simpa only [smul_eq_mul,mul_zero,mul_one,zero_add,add_zero,H_zero,H_one] using S

theorem H_chord_cap (N : ℕ) {u w C : ℝ} (U : u∈Icc (0:ℝ) 1)
    (C0 : 0<C) (C1 : C≤1) (W0 : 0≤w) (W : w≤C^3*(1-u)) :
    B N C*w≤H N (u+w) := by
  by_cases U1 : u=1
  · have WZ : w=0 := le_antisymm (by simpa [U1] using W) W0
    simp [U1,WZ,H_one]
  have u1 : u<1 := lt_of_le_of_ne U.2 U1
  have c3 : 0<C^3 := pow_pos C0 _
  let x := w/(1-u)
  have x0 : 0≤x := div_nonneg W0 (sub_pos.mpr u1).le
  have xC : x≤C^3 := (div_le_iff₀ (sub_pos.mpr u1)).2 W
  have CC : C^3≤1 := pow_le_one₀ C0.le C1
  let a := x/C^3
  have A0 : 0≤a := div_nonneg x0 c3.le
  have A1 : a≤1 := (div_le_one c3).2 xC
  have ax : a*C^3=x := div_mul_cancel₀ _ c3.ne'
  have Z : (0:ℝ)∈Icc (0:ℝ) 1 := by norm_num
  have O : (1:ℝ)∈Icc (0:ℝ) 1 := by norm_num
  have XC : C^3∈Icc (0:ℝ) 1 := ⟨c3.le,CC⟩
  have S := (H_concave N).2 XC Z A0 (sub_nonneg.mpr A1) (by ring)
  simp only [smul_eq_mul,H_zero,mul_zero,add_zero,ax] at S
  have XI : x∈Icc (0:ℝ) 1 := ⟨x0,xC.trans CC⟩
  have V := (H_concave N).2 XI O (sub_nonneg.mpr U.2) U.1 (by ring)
  have E : (1-u)*x+u=u+w := by
    dsimp [x]
    field_simp [(sub_pos.mpr u1).ne']
    <;> ring
  simp only [smul_eq_mul,H_one,mul_zero,mul_one,add_zero,E] at V
  calc
    B N C*w = (1-u)*(a*H N (C^3)) := by
      unfold B a x
      field_simp [c3.ne',(sub_pos.mpr u1).ne']
      <;> ring
    _ ≤ (1-u)*H N x := mul_le_mul_of_nonneg_left S (sub_nonneg.mpr U.2)
    _ ≤ _ := V

/-- Literal Appendix B.3 Step 2 entropy polynomial lower bound, all finite N. -/
theorem actual_B3_entropy_polynomial_lower (N : ℕ) {u v C : ℝ}
    (U : 0≤u) (V : 0≤v) (UV : u+v≤1) (C0 : 0<C) (C1 : C<1) :
    B N C*v-D N*u-(D N+B N C)*max 0 (v-C^3*(1-u)) ≤ H N (u+v)-H N u := by
  have U1 : u≤1 := by linarith only [V,UV]
  let w := min v (C^3*(1-u))
  have w0 : 0≤w := le_min V (mul_nonneg (pow_nonneg C0.le _) (sub_nonneg.mpr U1))
  have wv : w≤v := min_le_left _ _
  have cap : w≤C^3*(1-u) := min_le_right _ _
  have E : v-w=max 0 (v-C^3*(1-u)) := by
    rcases le_total v (C^3*(1-u)) with L|R
    · simp [w,min_eq_left L,max_eq_left (sub_nonpos.mpr L)]
    · simp [w,min_eq_right R,max_eq_right (sub_nonneg.mpr R)]
  have H0 : H N u≤D N*u := by
    have S := H_abs_bound N (x:=0) (y:=u) (by norm_num) ⟨U,U1⟩
    simp only [H_zero,sub_zero,abs_of_nonneg U] at S
    exact (le_abs_self _).trans S
  have Hp : B N C*w≤H N (u+w) := H_chord_cap N ⟨U,U1⟩ C0 C1.le w0 cap
  have L := H_abs_bound N (x:=u+w) (y:=u+v)
    ⟨add_nonneg U w0, (add_le_add_left wv u).trans UV⟩ ⟨add_nonneg U V,UV⟩
  rw [show u+v-(u+w)=v-w by ring,abs_of_nonneg (sub_nonneg.mpr wv)] at L
  have L' := (abs_sub_le_iff.mp L).2
  rw [←E]
  linarith only [H0,Hp,L',show B N C*v-(D N+B N C)*(v-w)=B N C*w-D N*(v-w) by ring]

end FranklV22YZExteriorEntropyPoly
#print axioms FranklV22YZExteriorEntropyPoly.actual_B3_entropy_polynomial_lower

