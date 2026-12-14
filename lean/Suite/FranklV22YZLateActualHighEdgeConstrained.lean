import Suite.FranklV22YZLateActualPairDerivative

namespace FranklV22YZLateActualHighEdgeConstrained
open Real Set
open FranklV22YZEarlyTangent (A0 A0_derivative)
open FranklV22YZLateTwoRootPrice
open FranklV22YZLateOuterPairBoxes (atomicSite bend)
open FranklV22YZLateActualPairDerivative (coordDerivative weight gap)

noncomputable def constrainedSite (α γ m k τ β η z : ℝ) :=
  α*A0 (z*z)+γ*((z/m)*(A0 (z*z)-k)+τ^2*m/z)-β*A0 z+η*m/z

theorem constrained_site_eq_original {α γ m k τ δ β η y : ℝ}
    (M : 0<m) (Y : 0.09≤y) (DL : A0 (y*y)≤k) (D0 : 0≤δ)
    (R : 0≤τ^2-δ*0.09/m^2) :
    atomicSite α γ m k τ δ β η y=constrainedSite α γ m k τ β η y := by
  unfold atomicSite constrainedSite twoBranch price
  rw [if_neg (fun T=>not_lt_of_ge (sub_nonpos.mpr DL) T.1),
    if_neg (fun T=>not_lt_of_ge (sub_nonpos.mpr DL) T.1),sq_sqrt R]
  have y0 : 0<y := by linarith only [Y]
  have H : (y/m)*(A0 (y*y)-k)+τ^2/(y/m) ≤
      (y/m)*(A0 (y*y)-k)+(τ^2-δ*0.09/m^2)/(y/m)+δ/m := by
    have P := mul_nonneg (div_nonneg D0 (mul_nonneg M.le y0.le)) (sub_nonneg.mpr Y)
    have E : δ/m-(δ*0.09/m^2)/(y/m)=δ/(m*y)*(y-0.09) := by
      field_simp [M.ne',y0.ne'] <;> ring
    linarith only [P,E,div_sub_div_same (τ^2) (δ*0.09/m^2) (y/m)]
  rw [min_eq_left H]
  congr 2
  field_simp [M.ne',y0.ne'] <;> ring

theorem actual_weight_dy {b x y : ℝ} (Y : y∈Ioo (0:ℝ) 1) (D : A0 x≠A0 y) :
    HasDerivAt (fun t=>weight b x t)
      (-(1-weight b x y)*coordDerivative y/(A0 x-A0 y)) y := by
  have D' := A0_derivative y Y
  have H := ((hasDerivAt_const y b).sub D').div
    ((hasDerivAt_const y (A0 x)).sub D') (sub_ne_zero.mpr D)
  convert H using 1
  let d := A0 x-A0 y
  let g := coordDerivative y
  let u := b-A0 y
  have hd : d≠0 := sub_ne_zero.mpr D
  change -(1-u/d)*g/d=((0-g)*d-u*(0-g))/d^2
  field_simp [hd]
  ring

theorem actual_gap_dy {x y : ℝ} (X : x∈Ioc (0:ℝ) 1) (Y : y∈Ioo (0:ℝ) 1) :
    HasDerivAt (fun t=>gap x t)
      (2*(x*coordDerivative (x*y)-y*coordDerivative (y*y))) y := by
  have xy : x*y∈Ioo (0:ℝ) 1 :=
    ⟨mul_pos X.1 Y.1,((mul_le_of_le_one_left Y.1.le X.2).trans_lt Y.2)⟩
  have yy : y*y∈Ioo (0:ℝ) 1 :=
    ⟨mul_pos Y.1 Y.1,(mul_le_of_le_one_right Y.1.le Y.2.le).trans_lt Y.2⟩
  have P := ((A0_derivative _ xy).comp y ((hasDerivAt_id y).const_mul x)).const_mul 2
  have U : HasDerivAt (fun z : ℝ=>z*z) (y+y) y := by
    simpa only [id_eq,one_mul,mul_one] using (hasDerivAt_id y).mul (hasDerivAt_id y)
  have Q := (A0_derivative _ yy).comp y (h:=fun z : ℝ=>z*z) U
  have H := ((P.sub_const (A0 (x*x))).sub Q)
  convert H using 1
  unfold coordDerivative
  simp only [id_eq,one_mul,mul_one]
  ring

theorem derivative_of_constrained_site {α γ m k τ β η y : ℝ} (Y : y∈Ioo (0:ℝ) 1)
    (M : 0<m) :
    HasDerivAt (constrainedSite α γ m k τ β η)
      (α*2*y*coordDerivative (y*y)+γ*((A0 (y*y)-k+2*y*y*coordDerivative (y*y))/m - τ^2*m/y^2)-
        β*coordDerivative y-η*m/y^2) y := by
  have yy : y*y∈Ioo (0:ℝ) 1 :=
    ⟨mul_pos Y.1 Y.1,(mul_le_of_le_one_right Y.1.le Y.2.le).trans_lt Y.2⟩
  have V : HasDerivAt (fun z : ℝ=>z*z) (y+y) y := by
    simpa only [id_eq,one_mul,mul_one] using (hasDerivAt_id y).mul (hasDerivAt_id y)
  have D := (A0_derivative _ yy).comp y (h:=fun z : ℝ=>z*z) V
  have I := hasDerivAt_id y
  have U := I.div_const m
  have K := (hasDerivAt_const y (τ^2*m)).div I Y.1.ne'
  have Q := (hasDerivAt_const y (η*m)).div I Y.1.ne'
  have H := (((D.const_mul α).add (((U.mul (D.sub_const k)).add K).const_mul γ)).sub
    ((A0_derivative y Y).const_mul β)).add Q
  convert H using 1
  unfold coordDerivative
  simp only [Function.comp_apply,id_eq,one_mul,mul_one,zero_mul,zero_sub]
  ring

private theorem grouped_y_derivative_algebra
    (α γ m τ β η x y w L P u g bal d : ℝ)
    (my : m≠0) (yy : y≠0) (sep : d≠0) :
    let c0 := 2*(α*(1-w)+γ*y/m)/y^3
    let v := -(1-w)*(L/y^2)/d
    (1-w)*((c0-(β+bal/d)/y^2)*L+
      (c0*P+γ*(u/m-τ^2*m/y^2)-η*m/y^2+2*α*w*x*g)) =
    (1-w)*(α*2*y*((L+P)/y^4)+γ*((u+2*y*y*((L+P)/y^4))/m-τ^2*m/y^2)-β*(L/y^2)-η*m/y^2)+
      v*bal+α*w*(1-w)*(2*(x*g-y*((L+P)/y^4))) := by
  dsimp only
  field_simp [my,yy,sep]
  ring

set_option maxHeartbeats 1800000 in
theorem actual_bend_grouped_high_edge_derivative {α γ m k τ β η x y b Fx : ℝ}
    (X : x∈Ioc (0:ℝ) 1) (Y : y∈Ioo (0:ℝ) 1)
    (M : 0<m) (D : A0 x≠A0 y) :
    let w := weight b x y
    let Fy := constrainedSite α γ m k τ β η y
    let balance := Fx-Fy+α*(1-2*w)*gap x y
    let c0 := 2*(α*(1-w)+γ*y/m)/y^3
    let c1 := c0-(β+balance/(A0 x-A0 y))/y^2
    let rest := c0*log (1+y)+γ*((A0 (y*y)-k)/m-τ^2*m/y^2)-η*m/y^2+
        2*α*w*x*coordDerivative (x*y)
    HasDerivAt (fun t=>bend Fx (constrainedSite α γ m k τ β η t) (α*gap x t) (weight b x t))
      ((1-w)*(c1*log (1-y)+rest)) y := by
  dsimp only
  let w := weight b x y
  have W := actual_weight_dy (b:=b) Y D
  have G := (actual_gap_dy X Y).const_mul α
  have W' := (hasDerivAt_const y (1:ℝ)).sub W
  have F := derivative_of_constrained_site (α:=α) (γ:=γ) (k:=k) (τ:=τ) (β:=β) (η:=η) Y M
  have H := ((W.mul_const Fx).add (W'.mul F)).add ((W.mul W').mul G)
  convert H using 1
  have L : log (1-y*y)=log (1-y)+log (1+y) := by
    rw [show (1-y*y)=(1-y)*(1+y) by ring,log_mul (sub_pos.mpr Y.2).ne'
      (by linarith only [Y.1] : 1+y≠0)]
  have wr : coordDerivative (y*y)=(log (1-y)+log (1+y))/y^4 := by
    unfold coordDerivative
    rw [L]
    congr 1
    ring
  let bal := Fx-constrainedSite α γ m k τ β η y+α*(1-2*w)*gap x y
  let g := coordDerivative (x*y)
  let v := -(1-w)*coordDerivative y/(A0 x-A0 y)
  rw [wr]
  change _ = _
  calc
    _ = (1-w)*(α*2*y*((log (1-y)+log (1+y))/y^4)+γ*((A0 (y*y)-k+
        2*y*y*((log (1-y)+log (1+y))/y^4))/m-τ^2*m/y^2)-
        β*(log (1-y)/y^2)-η*m/y^2) +v*bal+
        α*w*(1-w)*(2*(x*g-y*((log (1-y)+log (1+y))/y^4))) := by
      exact grouped_y_derivative_algebra α γ m τ β η x y w (log (1-y)) (log (1+y)) (A0 (y*y)-k)
        g bal (A0 x-A0 y) M.ne' Y.1.ne' (sub_ne_zero.mpr D)
    _ = _ := by
      change _ = _
      dsimp only [w,bal,g,v]
      simp only [coordDerivative]
      ring

end FranklV22YZLateActualHighEdgeConstrained
#print axioms FranklV22YZLateActualHighEdgeConstrained.constrained_site_eq_original
#print axioms FranklV22YZLateActualHighEdgeConstrained.actual_bend_grouped_high_edge_derivative
