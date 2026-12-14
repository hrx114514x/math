import Suite.FranklV22YZGateEnergy
import Suite.FranklV22ThreeCopyEntropyGrouping
import Suite.FranklV22YZExteriorGram
open scoped BigOperators
namespace FranklV22YZDiagonalGate
open Finset Real FranklV10Coupling FranklV22ThreeCopyEntropyGrouping
open FranklV22ThreeCopyKLGroup FranklV22ShiftEntropyConcave
theorem gate_diagonal_cap (x z : ℝ) (hx : x∈Set.Ioo 0 1)
    (hz : 0≤z) (hzx : z≤x) (hzc : z≤1-x) :
    h (x^2+z^2) ≤ 2*h x := by
  let b := x^2+z^2
  have hb : 0≤b := add_nonneg (sq_nonneg x) (sq_nonneg z)
  have hxB : 0≤x-b := by
    unfold b
    have h := mul_le_mul hzx hzc hz (by linarith [hx.1] : 0≤x)
    linarith
  have hB : 0≤1-2*x+b := by unfold b; nlinarith [sq_nonneg (1-x),sq_nonneg z]
  let v : Fin 4→ℝ := ![b,x-b,x-b,1-2*x+b]
  let q : Fin 4→ℝ := ![x^2,x*(1-x),x*(1-x),(1-x)^2]
  have hv (i : Fin 4) : 0≤v i := by fin_cases i <;> first | exact hb | exact hxB | exact hB
  have h1x : 0 < 1-x := sub_pos.mpr hx.2
  have hq (i : Fin 4) : 0<q i := by fin_cases i <;> first | exact sq_pos_of_pos hx.1 | exact mul_pos hx.1 h1x | exact sq_pos_of_pos h1x
  have hv1 : ∑ i,v i=1 := by simp [Fin.sum_univ_four,v]; ring
  have hq1 : ∑ i,q i=1 := by simp [Fin.sum_univ_four,q]; ring
  have H := kl_group (univ : Finset (Fin 4)) v q (fun i _ => hv i) (fun i _ => hq i)
    (by rw [hq1]; norm_num)
  rw [hv1,hq1] at H
  have Z : term 1 1 = 0 := by simp [term]
  rw [Z] at H
  simp_rw [term_log (hv _) (hq _)] at H
  have TT (i : Fin 4) : v i*log (v i) = -entropyTerm (v i) := by simp [entropyTerm]
  simp_rw [TT] at H
  have HQ : (∑ i,v i*log (q i)) = 2*(x*log x+(1-x)*log (1-x)) := by
    rw [Fin.sum_univ_four]
    change b*log (x^2)+(x-b)*log (x*(1-x))+(x-b)*log (x*(1-x))+(1-2*x+b)*log ((1-x)^2) = _
    simp only [Real.log_pow,Real.log_mul hx.1.ne' h1x.ne']
    ring
  rw [Finset.sum_sub_distrib,Finset.sum_neg_distrib,HQ] at H
  let u : Fin 3→ℝ := ![x-b,x-b,1-2*x+b]
  have hu (i : Fin 3) : 0≤u i := by fin_cases i <;> first | exact hxB | exact hB
  have uu : (∑ i,u i)=1-b := by simp [Fin.sum_univ_three,u]; ring
  have U := fiber_entropy u hu
  rw [uu] at U
  simp [Fin.sum_univ_three,u] at U
  simp [Fin.sum_univ_four,v] at H
  change h b ≤ 2*h x
  unfold h
  unfold entropyTerm at H U
  linarith only [H,U]
theorem closed_diagonal_cap (x z : ℝ) (hx : x∈Set.Icc 0 1)
    (hz : 0≤z) (hzx : z≤x) (hzc : z≤1-x) :
    h (x^2+z^2) ≤ 2*h x := by
  rcases eq_or_lt_of_le hx.1 with hx0|hx0
  · have hz0 : z=0 := by linarith
    simp [←hx0,hz0,h]
  rcases eq_or_lt_of_le hx.2 with hx1|hx1
  · have hz0 : z=0 := by linarith
    simp [hx1,hz0,h]
  exact gate_diagonal_cap x z ⟨hx0,hx1⟩ hz hzx hzc
theorem actual_diagonal_nonneg (x z : ℝ) (hx : x∈Set.Icc 0 1)
    (hz : 0≤z) (hzx : z≤x) (hzc : z≤1-x) :
    0 ≤ h (x^2+z^2) := by
  have H := mul_le_mul hzx hzc hz hx.1
  have hR : x^2+z^2≤1 := by nlinarith [hx.2]
  have hL : 0≤x^2+z^2 := by positivity
  unfold h
  have h1 := Real.log_nonpos hL hR
  have h2 := Real.log_nonpos (sub_nonneg.mpr hR) (by linarith)
  nlinarith only [mul_nonpos_of_nonneg_of_nonpos hL h1,
    mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hR) h2]
theorem actual_shared_gate_energy {J : Type*} [Fintype J] (w x z : J→ℝ) (t : ℝ)
    (hw : ∀ i,0≤w i) (hn : ∑ i,w i=1) (hx : ∀ i,x i∈Set.Icc 0 1)
    (hz : ∀ i,0≤z i ∧ z i≤x i ∧ z i≤1-x i) :
    let f := fun i => Real.sqrt (h ((x i)^2+(z i)^2))
    let U := univ.filter (fun i => t ≤ x i)
    let L := univ.filter (fun i => x i<t)
    let A := ∑ i∈U,w i*x i
    (∑ i∈U,w i*f i)^2+(∑ i∈L,w i*f i)^2/(1-A) ≤ 2*(∑ i,w i*h (x i)) := by
  apply FranklV22YZGateEnergy.threshold_gate_le_two_entropy w x _ _ t hw hn (fun i => (hx i).2)
  intro i
  rw [sq_sqrt (actual_diagonal_nonneg _ _ (hx i) (hz i).1 (hz i).2.1 (hz i).2.2)]
  exact closed_diagonal_cap _ _ (hx i) (hz i).1 (hz i).2.1 (hz i).2.2
end FranklV22YZDiagonalGate
#print axioms FranklV22YZDiagonalGate.gate_diagonal_cap
#print axioms FranklV22YZDiagonalGate.actual_shared_gate_energy
