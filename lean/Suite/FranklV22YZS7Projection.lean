import Suite.FranklV22YZExteriorGram
namespace FranklV22YZS7Projection
open Real Set Filter Topology Finset
open FranklV22YZExteriorGram FranklV22ShiftEntropySeries FranklV22ShiftEntropyConcave
open scoped BigOperators

private theorem gram_kernel_limit (x y : ℝ) (hx : x∈Icc (0:ℝ) 1) (hy : y∈Icc (0:ℝ) 1) :
    Tendsto (fun N=>x*y*F x y N) atTop (𝓝 (D x y)) := by
  rcases eq_or_lt_of_le hx.1 with X|X
  · rw [←X]
    simp only [D,h,zero_mul,zero_mul,mul_zero,log_one,log_zero,sub_zero,
      neg_zero,add_zero,zero_add,tendsto_const_nhds]
  rcases eq_or_lt_of_le hy.1 with Y|Y
  · rw [←Y]
    simp only [D,h,mul_zero,zero_mul,log_one,log_zero,sub_zero,
      neg_zero,add_zero,zero_add,tendsto_const_nhds]
  convert (gram_limit X hx.2 Y hy.2).const_mul (x*y) using 1
  unfold D
  field_simp [X.ne',Y.ne']
  ring

theorem exterior_gram_psd {I : Type*} [Fintype I] (x c : I→ℝ)
    (hx : ∀ i,x i∈Icc (0:ℝ) 1) :
    0≤∑ i,∑ j,c i*c j*D (x i) (x j) := by
  let T (N : ℕ) := ∑ i,∑ j,c i*c j*(x i*x j*F (x i) (x j) N)
  have L : Tendsto T atTop (𝓝 (∑ i,∑ j,c i*c j*D (x i) (x j))) :=
    tendsto_finset_sum _ (fun i _=>tendsto_finset_sum _ (fun j _=>
      (gram_kernel_limit (x i) (x j) (hx i) (hx j)).const_mul (c i*c j)))
  apply ge_of_tendsto L
  apply Eventually.of_forall
  intro N
  let v (i : I) (k : ℕ) := c i*x i*(1-(x i)^(k-1))
  have E (i j : I) : c i*c j*(x i*x j*F (x i) (x j) N)=
      ∑ k∈range N,coef k*(v i k*v j k) := by
    unfold F
    simp_rw [mul_sum]
    apply sum_congr rfl
    intro k _
    unfold v
    ring
  unfold T
  simp_rw [E]
  have J (i : I) : (∑ j,∑ k∈range N,coef k*(v i k*v j k))=
      ∑ k∈range N,∑ j,coef k*(v i k*v j k) := sum_comm
  simp_rw [J]
  rw [sum_comm]
  apply sum_nonneg
  intro k _
  simp_rw [←mul_sum]
  simp only [← Finset.sum_mul]
  let S : ℝ := ∑ i,v i k
  change 0 ≤ coef k * (S * S)
  simpa only [pow_two] using mul_nonneg (coef_nonneg k) (sq_nonneg S)
#print axioms exterior_gram_psd



theorem residual_quadratic (x y t : ℝ) (hx : x∈Icc (0:ℝ) 1) (hy : y∈Icc (0:ℝ) 1)
    (ht : t∈Icc (0:ℝ) 1) (ht0 : 0<D t t) (u v : ℝ) :
    0≤(D x x-(D x t)^2/D t t)*u^2+
      2*(D x y-D x t*D y t/D t t)*u*v+(D y y-(D y t)^2/D t t)*v^2 := by
  let z := -(u*D x t+v*D y t)/D t t
  let f : Fin 3→ℝ := ![x,y,t]
  let c : Fin 3→ℝ := ![u,v,z]
  have W := exterior_gram_psd f c (fun i=>by fin_cases i <;> assumption)
  have XY : D y x=D x y := by unfold D; ring
  have YT : D t y=D y t := by unfold D; ring
  have XT : D t x=D x t := by unfold D; ring
  have f2 : (![x,y,t] : Fin 3→ℝ) 2=t := rfl
  have c2 : (![u,v,z] : Fin 3→ℝ) 2=z := rfl
  norm_num [Fin.sum_univ_three,f,c,f2,c2,XY,YT,XT] at W
  convert W using 1
  unfold z
  field_simp [ht0.ne']
  ring
#print axioms residual_quadratic

theorem cauchy_of_quadratic (A B C : ℝ)
    (h : ∀ u v : ℝ,0≤A*u^2+2*B*u*v+C*v^2) :
    0≤A ∧ 0≤C ∧ B≤sqrt A*sqrt C := by
  classical
  have ha : 0≤A := by simpa using h 1 0
  have hc : 0≤C := by simpa using h 0 1
  refine ⟨ha,hc,?_⟩
  by_cases A0 : A=0
  · have B0 : B=0 := by
      by_contra BN
      have U := h (-(C+1)/(2*B)) 1
      have X : A*(-(C+1)/(2*B))^2+2*B*(-(C+1)/(2*B))*1+C*1^2=(-1:ℝ) := by
        rw [A0]
        field_simp [BN] <;> ring
      rw [X] at U
      norm_num at U
    simp [A0,B0]
  by_cases C0 : C=0
  · have B0 : B=0 := by
      by_contra BN
      have U := h 1 (-(A+1)/(2*B))
      have X : A*1^2+2*B*1*(-(A+1)/(2*B))+C*(-(A+1)/(2*B))^2=(-1:ℝ) := by
        rw [C0]
        field_simp [BN] <;> ring
      rw [X] at U
      norm_num at U
    simp [C0,B0]
  have X : 0<sqrt A := sqrt_pos.2 (lt_of_le_of_ne ha (Ne.symm A0))
  have Y : 0<sqrt C := sqrt_pos.2 (lt_of_le_of_ne hc (Ne.symm C0))
  have H := h (sqrt C) (-sqrt A)
  have E : A*(sqrt C)^2+2*B*sqrt C*(-sqrt A)+C*(-sqrt A)^2=
      2*sqrt A*sqrt C*(sqrt A*sqrt C-B) := by
    calc
      _ = (sqrt A)^2*(sqrt C)^2+2*B*sqrt C*(-sqrt A)+(sqrt C)^2*(-sqrt A)^2 := by
        rw [sq_sqrt ha,sq_sqrt hc]
      _ = _ := by ring
  rw [E] at H
  by_contra! N
  have U := mul_neg_of_pos_of_neg (by positivity : 0<2*sqrt A*sqrt C) (sub_neg.mpr N)
  exact (not_lt_of_ge H) U

noncomputable def anchorProjection (x t : ℝ) := D x t/sqrt (D t t)
noncomputable def orthogonalResidual (x t : ℝ) := sqrt (D x x-(anchorProjection x t)^2)

theorem actual_anchor_decomposition (x y t : ℝ) (hx : x∈Icc (0:ℝ) 1) (hy : y∈Icc (0:ℝ) 1)
    (ht : t∈Icc (0:ℝ) 1) (ht0 : 0<D t t) :
    D x y≤anchorProjection x t*anchorProjection y t+orthogonalResidual x t*orthogonalResidual y t := by
  have H := cauchy_of_quadratic _ _ _ (residual_quadratic x y t hx hy ht ht0)
  simp only [orthogonalResidual,anchorProjection,div_mul_div_comm,←pow_two,div_pow,sq_sqrt ht0.le]
  linarith only [H.2.2]
#print axioms actual_anchor_decomposition

end FranklV22YZS7Projection
