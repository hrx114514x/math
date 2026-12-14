import Suite.PrattResumeLabelBoundaryAPNumeric
import Suite.PrattResumeLabelCenteredBaseMoment
import Suite.PrattResumeLabelMomentEnvelope
import Suite.PrattResumeLabelRenewalMass

namespace Pratt
open MeasureTheory Set
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 2700000

theorem pratt_label_actual_centered_envelope
    (g : ℕ→ℝ) (hg : ∀ q,q.Prime→|g q|≤1) (c d u : ℝ) (hc : |c|≤8)
    (hd : 0≤d) (hu : 0≤u) :
    0≤prattLabelMomentEnvelope (prattLabelCenteredActualMoment g c) d u ∧
    ∀ t,0≤t→t≤u→prattLabelCenteredActualMoment g c t≤
      prattLabelMomentEnvelope (prattLabelCenteredActualMoment g c) d u*(1+t)^d := by
  let A := prattLabelCenteredActualMoment g c
  let W := prattLabelMomentEnvelope A d u
  let S := (fun t=>A t/(1+t)^d) '' Icc 0 u
  obtain ⟨D,hD,hDB⟩ := pratt_label_centered_base_moment
  have hPos (t : ℝ) : 0≤A t := by
    unfold A prattLabelCenteredActualMoment prattLabelRenewalProfile prattLabelExpPrimeSum
    exact mul_nonneg (Real.exp_pos _).le (Finset.sum_nonneg (fun _ _=>sq_nonneg _))
  have hBdd : BddAbove S := by
    use D*(1+u)
    rintro _ ⟨t,ht,rfl⟩
    have hPow : 1≤(1+t)^d := by
      simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_le
        (by linarith [ht.1] : 1≤1+t) hd
    exact (div_le_self (hPos t) hPow).trans
      ((hDB g hg c hc t ht.1).trans (mul_le_mul_of_nonneg_left (by linarith [ht.2]) hD.le))
  have hMax (t : ℝ) (ht : 0≤t) (hTU : t≤u) : A t/(1+t)^d≤W :=
    le_csSup hBdd ⟨t,⟨ht,hTU⟩,rfl⟩
  refine ⟨(div_nonneg (hPos 0) (by positivity)).trans (hMax 0 le_rfl hu),?_⟩
  intro t ht hTU
  exact (div_le_iff₀ (Real.rpow_pos_of_pos (by linarith) _)).mp (hMax t ht hTU)

theorem pratt_label_centered_AP_boundary_cell
    : ∃ B A C : ℝ,10<B ∧ 0<A ∧ 0<C ∧ ∀ (X Q M : ℕ),
      Real.exp (10000+Real.exp 2)≤(Q:ℝ) → 0<M →
      let U := Real.log (X:ℝ)
      let ell := Real.log (Q:ℝ)
      let v := Real.log (M:ℝ)
      2≤U → 1<Real.log ell → U/2≤ell → ell≤U → B*Real.log U≤v → v≤2*ell →
      1≤10*Real.log U → 10*Real.log U≤ell/4 →
      (M:ℝ)*(Q:ℝ)≤2*(X:ℝ) → 2*Q≤X →
      ∀ (g : ℕ→ℝ) (c d u : ℝ), (∀ q,q.Prime→|g q|≤1) → |c|≤8 → 0≤d → U≤u →
        prattLabelAPActualCell X Q M (fun q=>(prattLabelCentered g c q)^2) ≤
          8*A*(X:ℝ)*(prattLabelMomentEnvelope (prattLabelCenteredActualMoment g c) d u*(1+U)^d)*
            prattLabelBoundaryKernel U v+4*C*(X:ℝ)*U^(-8:ℝ) := by
  obtain ⟨B,A,hB,hA,hAP⟩ := pratt_label_boundary_AP_cell_numeric
  let C₀ := 2/Real.log 2+8
  have hC₀ : 0<C₀ := by unfold C₀; positivity
  refine ⟨B,A,C₀^2,hB,hA,sq_pos_of_pos hC₀,?_⟩
  intro X Q M hQ hM
  dsimp only
  intro hU hElllog hEllLo hEll hV hVmax hH hHmax hMQ hQX
  intro g c d u hg hc hd hu
  let U := Real.log (X:ℝ)
  let Y := prattLabelCentered g c
  let W := prattLabelMomentEnvelope (prattLabelCenteredActualMoment g c) d u
  let v := Real.log (2*(Q:ℝ))
  have hUP : 0<U := by unfold U; linarith
  have hv : 0≤v := by
    have HQ : 1≤(Q:ℝ) := by
      exact (Real.one_le_exp (by positivity : 0≤10000+Real.exp 2)).trans hQ
    exact Real.log_nonneg (by linarith)
  have hQ₀ : 0<(Q:ℝ) := (Real.exp_pos _).trans_le hQ
  have hvU : v≤U := Real.log_le_log (by positivity) (by exact_mod_cast hQX)
  have hW := pratt_label_actual_centered_envelope g hg c d u hc hd (hUP.le.trans hu)
  have hP (j : ℕ) (hj : j<Q) : Q+1+j≤2*Q := by omega
  have hS (j : ℕ) (hj : j<Q) (hp : (Q+1+j).Prime) : Y (Q+1+j)^2≤C₀^2*U^2 := by
    have H := pratt_label_centered_actual_pointwise g c hg hc _ hp
    have H' : Real.log ((Q+1+j:ℕ):ℝ)≤U := Real.log_le_log
      (by exact_mod_cast hp.pos) (by exact_mod_cast (hP j hj).trans hQX)
    have H₀ := H.trans (mul_le_mul_of_nonneg_left H' hC₀.le)
    have H₁ := (sq_le_sq₀ (abs_nonneg _) (mul_nonneg hC₀.le hUP.le)).mpr H₀
    simpa only [sq_abs,mul_pow] using H₁
  have hFin :
       (∑ j∈(Finset.range Q).filter (fun j=>(Q+1+j).Prime),Y (Q+1+j)^2) ≤
        2*(Q:ℝ)*(W*(1+U)^d) := by
    let P := (Finset.range Q).filter (fun j=>(Q+1+j).Prime)
    let S := prattLabelExpPrimeCut v
    have hP' : P.image (fun j=>Q+1+j)⊆S := by
      intro q hq
      obtain ⟨j,hj,rfl⟩:=Finset.mem_image.mp hq
      obtain ⟨hjQ,hp⟩:=Finset.mem_filter.mp hj
      have hqR : ((Q+1+j:ℕ):ℝ)≤2*(Q:ℝ) := by exact_mod_cast hP j (Finset.mem_range.mp hjQ)
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp.pos,Nat.le_floor
        (hqR.trans_eq (Real.exp_log (by positivity : 0<2*(Q:ℝ))).symm)⟩,hp⟩
    have hSS : (∑ q∈S,Y q^2)≤2*(Q:ℝ)*(W*(1+U)^d) := by
      have H := hW.2 v hv (hvU.trans hu)
      have HH : prattLabelCenteredActualMoment g c v≤W*(1+U)^d :=
        H.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by linarith) (by linarith) hd) hW.1)
      change Real.exp (-v)*(∑ q∈S,Y q^2)≤_ at HH
      rw [Real.exp_neg] at HH
      have H₀ : (∑ q∈S,Y q^2)/Real.exp v≤W*(1+U)^d := by rw [div_eq_inv_mul]; exact HH
      have H₁ := (div_le_iff₀ (Real.exp_pos v)).mp H₀
      rw [show Real.exp v=2*(Q:ℝ) from Real.exp_log (by positivity)] at H₁
      simpa only [mul_comm ((W:ℝ)*(1+U)^d)] using H₁
    change (∑ j∈P,Y (Q+1+j)^2)≤_
    have hI : Set.InjOn (fun j : ℕ=>Q+1+j) (↑P : Set ℕ) := by
      intro j _ k _ h
      change Q+1+j=Q+1+k at h
      omega
    have HE : (∑ q∈P.image (fun j=>Q+1+j),Y q^2)=∑ j∈P,Y (Q+1+j)^2 := Finset.sum_image hI
    rw [←HE]
    exact (Finset.sum_le_sum_of_subset_of_nonneg hP' (fun _ _ _=>sq_nonneg _)).trans hSS
  exact hAP X Q M hQ hM hU hElllog hEllLo hEll hV hVmax hH hHmax hMQ
    (fun q=>Y q^2) (C₀^2) (W*(1+U)^d) (sq_nonneg _)
    (mul_nonneg hW.1 (Real.rpow_nonneg (by linarith) _))
    (fun _=>sq_nonneg _) hS hFin

#print axioms pratt_label_centered_AP_boundary_cell
end
end Pratt
