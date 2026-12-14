import Suite.PPTV23SeparableInteriorBall
import Suite.PPTV23PTTail
import Suite.PPTV23PSDUniformEntries

namespace LeanSuite.PPTSlot
open Filter
open scoped Matrix BigOperators ComplexOrder Topology
noncomputable section
variable {A : Type} [Fintype A] [DecidableEq A] [Nonempty A]
local notation "M" => Matrix A A ℂ
local notation "L" => M→ₗ[ℂ]M
local notation "C" => Matrix (A×A) (A×A) ℂ
local notation "D" => (depolarizeMap : L)
local notation "J" => PPTChoi.choi

theorem mapPower0_succ_iter (G : L) (n : ℕ) : mapPower0 G (n+1)=iterPositive G n := by
  induction n with
  | zero => simp [mapPower0,iterPositive]
  | succ n ih => rw [mapPower0,ih,iterPositive]

theorem noisyOrbit_finite_EB (G : L) (p : (J G).PosSemidef)
    (u : G 1=1) (tr : ∀ X,(G X).trace=X.trace) (t : ℝ) (t0 : 0<t) (t1 : t<1) :
    ∀ᶠ n : ℕ in atTop, productSeparable (J (iterPositive ((t:ℂ)•G+((1-t:ℝ):ℂ)•D) n)) := by
  let V := (t:ℂ)•G+((1-t:ℝ):ℂ)•D
  let a : ℝ := (Fintype.card A:ℝ)⁻¹
  have a0 : 0<a := by dsimp [a]; positivity
  have Df : J D=(a:ℂ)•(1:C) := by
    rw [depolarizeMap_choi]
    simp [a]
  have h (n : ℕ) : (J (iterPositive G n)).PosSemidef := by
    rw [←mapPower0_succ_iter]
    exact mapPower0_choi_psd G p _
  have hj (n : ℕ) : (J (iterPositive G n)).trace.re=Fintype.card A := by
    rw [←mapPower0_succ_iter,choi_trace_tp_actual _ (mapPower0_unital_tp G u tr (n+1)).2]
    simp
  let Bnd : ℝ := (Fintype.card (A×A):ℝ)^2 * (Fintype.card A:ℝ) + entryMass (J D)
  have b (n : ℕ) : entryMass (J (iterPositive G n)-J D)≤Bnd := by
    have first : entryMass (J (iterPositive G n)) ≤ (Fintype.card (A×A):ℝ)^2*(Fintype.card A:ℝ) := by
      unfold entryMass
      calc
        _ ≤ ∑ _ : A×A,∑ _ : A×A,(Fintype.card A:ℝ) := Finset.sum_le_sum (fun i _ =>
          Finset.sum_le_sum (fun j _ => (psd_entry_le_trace _ (h n) i j).trans_eq (hj n)))
        _ = _ := by simp [nsmul_eq_mul,pow_two,mul_assoc]
    have z := entryMass_add_le_local (J (iterPositive G n)) (-J D)
    rw [←sub_eq_add_neg,entryMass_neg_exact] at z
    exact z.trans (add_le_add_right first _)
  have form (n : ℕ) : J (iterPositive V n)-J D =
      ((t^(n+1):ℝ):ℂ)•(J (iterPositive G n)-J D) := by
    unfold V
    rw [Complex.ofReal_sub,Complex.ofReal_one,depolarize_mix_powers G (t:ℂ) tr u,
      choi_add_linear,choi_smul_linear,choi_smul_linear,Complex.ofReal_pow]
    module
  have pw : Tendsto (fun n : ℕ => t^(n+1)*Bnd) atTop (𝓝 0) := by
    have w := (tendsto_pow_atTop_nhds_zero_of_lt_one t0.le t1).comp (tendsto_add_atTop_nat 1)
    simpa using w.mul (tendsto_const_nhds (x:=Bnd))
  filter_upwards [pw.eventually_lt_const (show 0<a/4 by positivity)] with n hn
  change productSeparable (J (iterPositive V n))
  apply separable_scaled_identity_entryMass_ball _ a a0
  · rw [←mapPower0_succ_iter]
    apply (mapPower0_choi_psd V _ (n+1)).isHermitian
    unfold V
    rw [choi_add_linear,choi_smul_linear,choi_smul_linear]
    exact (LeanSuite.GlueV10.real_smul_psd _ t0.le p).add
      (LeanSuite.GlueV10.real_smul_psd _ (sub_nonneg.mpr t1.le) depolarize_choi_rational_ppt.1)
  · rw [←Df,form,entryMass_smul_exact,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg t0.le _)]
    exact ((mul_le_mul_of_nonneg_left (b n) (pow_nonneg t0.le _)).trans hn.le)

#print axioms noisyOrbit_finite_EB
end
end LeanSuite.PPTSlot
