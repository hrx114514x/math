import Suite.FranklV22ThreeCopyTensorKL
import Suite.FranklV22ThreeCopyPinsker


namespace FranklV22ThreeCopyDensityBound
open Real Finset FranklV22ThreeCopyKLGroup FranklV22ThreeCopyTensorKL
open FranklV22ThreeCopyPinsker FranklV22ThreeCopyMaxRepair
noncomputable section
variable {J A : Type*} [Fintype J] [Fintype A] [DecidableEq J] [DecidableEq A]

/-- Entropic repair budget for one conditioned active arm. The pointwise
conditional domination by the tensor reference is the only probabilistic
input. The output is the exact √(k log(1/w)/2) sum-of-row-TV bound. -/
theorem conditioned_rows_repair (P : (J→A)→ℝ) (q : A→ℝ) (w : ℝ)
    (hw : 0<w) (hw1 : w≤1) (hq : ∀ a,0<q a) (hqT : ∑ a,q a=1)
    (hp : ∀ x,0≤P x) (hpT : ∑ x,P x=1)
    (hdom : ∀ x,P x≤(∏ j,q (x j))/w) :
    (∑ j,loss (marginal P j) q)≤sqrt ((Fintype.card J:ℝ)*log (1/w)/2) := by
  have hh (x : J→A) : term (P x) (∏ j,q (x j))≤P x*log (1/w) := by
    rcases eq_or_lt_of_le (hp x) with he|he
    · simp [←he,term]
    have hQ : 0<∏ j,q (x j) := prod_pos (fun j _ => hq (x j))
    have h := hdom x
    have h' : P x/(∏ j,q (x j))≤1/w := by
      apply (div_le_div_iff₀ hQ hw).mpr
      simpa only [one_mul] using (le_div_iff₀ hw).mp h
    exact mul_le_mul_of_nonneg_left (log_le_log (div_pos he hQ) h') he.le
  have hKL := sum_le_sum (s:=univ) (fun x _ => hh x)
  rw [←sum_mul,hpT,one_mul] at hKL
  have hRows := (tensor_kl_rows P q hp hpT hq).trans hKL
  have hpins (j : J) : 2*(loss (marginal P j) q)^2≤∑ a,term (marginal P j a) (q a) :=
    finite_pinsker (marginal P j) q (marginal_nn P hp j) hq ((marginal_total P j).trans hpT) hqT
  have hsum := (sum_le_sum (s:=univ) (fun j _ => hpins j)).trans hRows
  rw [←mul_sum] at hsum
  have hcs := sum_mul_sq_le_sq_mul_sq (univ : Finset J) (fun _ => (1:ℝ)) (fun j => loss (marginal P j) q)
  simp only [one_mul,one_pow,sum_const,card_univ,nsmul_eq_mul,mul_one] at hcs
  have hx : 0≤log (1/w) := log_nonneg ((one_le_div hw).mpr hw1)
  have hsq : (∑ j,loss (marginal P j) q)^2 ≤ (Fintype.card J:ℝ)*log (1/w)/2 := by
    apply hcs.trans
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left ((le_div_iff₀ (by norm_num : (0:ℝ)<2)).mpr (by linarith only [hsum])) (by positivity)
  exact le_sqrt_of_sq_le hsq

end
end FranklV22ThreeCopyDensityBound
#print axioms FranklV22ThreeCopyDensityBound.conditioned_rows_repair
