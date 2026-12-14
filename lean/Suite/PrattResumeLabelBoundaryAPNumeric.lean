import Suite.PrattResumeLabelCenteredBoundaryAPCell

namespace Pratt
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 2500000

def prattLabelBoundaryKernel (U v : ℝ) : ℝ :=
  (1+10*Real.log U/v)/U+1/(v*(1+Real.log (v/Real.log U))^2)

/-- Quantitative bound of one actual (source prime, dividing prime)
large-multiplier cell in the boundary diagonal, in the manuscript's
source-scale variables. -/
theorem pratt_label_boundary_AP_cell_numeric :
    ∃ B A : ℝ,10<B ∧ 0<A ∧ ∀ (X Q M : ℕ),
      Real.exp (10000+Real.exp 2)≤(Q:ℝ) → 0<M →
      let U := Real.log (X:ℝ)
      let ell := Real.log (Q:ℝ)
      let v := Real.log (M:ℝ)
      2≤U → 1<Real.log ell → U/2≤ell → ell≤U → B*Real.log U≤v → v≤2*ell →
      1≤10*Real.log U → 10*Real.log U≤ell/4 →
      (M:ℝ)*(Q:ℝ)≤2*(X:ℝ) →
      ∀ (w : ℕ→ℝ) (C W : ℝ),0≤C → 0≤W → (∀ q,0≤w q) →
        (∀ j<Q,(Q+1+j).Prime→w (Q+1+j)≤C*U^2) →
        (∑ j∈(Finset.range Q).filter (fun j=>(Q+1+j).Prime),w (Q+1+j))≤2*(Q:ℝ)*W →
        prattLabelAPActualCell X Q M w ≤
          8*A*(X:ℝ)*W*prattLabelBoundaryKernel U v+4*C*(X:ℝ)*U^(-8:ℝ) := by
  obtain ⟨B,A,hB,hA,hAP⟩:=pratt_label_weighted_AP_dyad
  refine ⟨B,A,hB,hA,?_⟩
  intro X Q M hQ hM
  dsimp only
  intro hU hElllog hEllLower hEllUpper hV hVmax hH hHmax hMQ w C W hC hW hw hWB hTotal
  let U := Real.log (X:ℝ)
  let ell := Real.log (Q:ℝ)
  let v := Real.log (M:ℝ)
  let H := 10*Real.log U
  let K := prattLabelBoundaryKernel U v
  have hB₀ : 0<B := by linarith
  have hU₀ : 0<U := by unfold U; linarith
  have hE : 0<ell := by change U/2≤ell at hEllLower; linarith
  have hUl : 0<Real.log U := Real.log_pos (by change 2≤U at hU; linarith)
  have hEl : 0<Real.log ell := by change 1<Real.log ell at hElllog; linarith
  have hLE : Real.log ell≤Real.log U := Real.log_le_log hE hEllUpper
  have hv : 0<v := (mul_pos hB₀ hUl).trans_le hV
  have hVU : Real.log U≤v :=
    (le_mul_of_one_le_left hUl.le (by linarith)).trans hV
  have hAm : 0≤(1+H/v)/ell+1/(v*(1+Real.log (v/Real.log ell))^2) := by
    unfold H
    positivity
  have hK : 0≤K := by unfold K prattLabelBoundaryKernel; positivity
  have hFirst : (1+H/v)/ell≤2*((1+H/v)/U) := by
    refine (div_le_div_of_nonneg_left (by unfold H; positivity) (by positivity)
      (show U/2≤ell from hEllLower)).trans_eq ?_
    ring
  have hCompare : 1/(v*(1+Real.log (v/Real.log ell))^2) ≤
      1/(v*(1+Real.log (v/Real.log U))^2) := by
    have H := Real.log_le_log (div_pos hv hUl) (div_le_div_of_nonneg_left hv.le hEl hLE)
    have hUlog : 0≤Real.log (v/Real.log U) := Real.log_nonneg
      ((le_div_iff₀ hUl).mpr (by simpa using hVU))
    have hh :
        (1+Real.log (v/Real.log U))^2≤(1+Real.log (v/Real.log ell))^2 := by
      apply (sq_le_sq₀ (by linarith) (by linarith)).mpr
      linarith
    exact one_div_le_one_div_of_le (mul_pos hv (sq_pos_of_pos (by linarith)))
      (mul_le_mul_of_nonneg_left hh hv.le)
  have hAmpl : ((1+H/v)/ell+1/(v*(1+Real.log (v/Real.log ell))^2))≤2*K := by
    have H' : 0≤1/(v*(1+Real.log (v/Real.log U))^2) := by positivity
    unfold K prattLabelBoundaryKernel
    change (1+H/v)/ell+1/(v*(1+Real.log (v/Real.log ell))^2)≤_
    unfold H at hFirst
    linarith
  have hMain := hAP Q M H hQ hM (show B*Real.log ell≤v from
    (mul_le_mul_of_nonneg_left hLE hB₀.le).trans hV) hVmax hH hHmax w (C*U^2)
    (by positivity) (fun j hj hp=>⟨hw _,hWB j hj hp⟩)
  have hGood :
      A*(M:ℝ)*((1+H/v)/ell+1/(v*(1+Real.log (v/Real.log ell))^2))*
       (∑ j∈(Finset.range Q).filter (fun j=>(Q+1+j).Prime),w (Q+1+j))
        ≤ 8*A*(X:ℝ)*W*K := by
    calc
      _ ≤ A*(M:ℝ)*(2*K)*(2*(Q:ℝ)*W) := mul_le_mul
        (mul_le_mul_of_nonneg_left hAmpl (by positivity)) hTotal (Finset.sum_nonneg (fun _ _=>hw _)) (by positivity)
      _ = (4*A*W*K)*((M:ℝ)*(Q:ℝ)) := by ring
      _ ≤ (4*A*W*K)*(2*(X:ℝ)) := mul_le_mul_of_nonneg_left hMQ (by positivity)
      _ = _ := by ring
  have hExp : Real.exp (-H)=U^(-10:ℝ) := by
    unfold H
    rw [Real.rpow_def_of_pos hU₀]
    congr 1
    ring
  have hPow : U^(-10:ℝ)*U^2=U^(-8:ℝ) := by
    rw [←Real.rpow_natCast U 2,←Real.rpow_add hU₀]
    norm_num
  have hBad : 2*(Q:ℝ)*Real.exp (-H)*((M:ℝ)*(C*U^2))≤4*C*(X:ℝ)*U^(-8:ℝ) := by
    rw [hExp]
    calc
      _ = (2*C*(U^(-10:ℝ)*U^2))*((M:ℝ)*(Q:ℝ)) := by ring
      _ ≤ (2*C*(U^(-10:ℝ)*U^2))*(2*(X:ℝ)) := mul_le_mul_of_nonneg_left hMQ (by positivity)
      _ = _ := by rw [hPow]; ring
  exact (pratt_label_AP_actual_cell_le X Q M w hw).trans
    (hMain.trans (add_le_add hGood hBad))

#print axioms pratt_label_boundary_AP_cell_numeric
end
end Pratt
