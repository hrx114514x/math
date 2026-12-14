import Suite.PPTV24ReferenceEntropyDeficit
import Suite.PPTV24FastResetProperties
namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators ComplexOrder Kronecker
open LeanSuite.GlueV10 (marginalL)
noncomputable section

theorem referenceEntropyDeficit_nonneg {A R : Type}
    [Fintype A] [DecidableEq A] [Nonempty A] [Fintype R] [DecidableEq R]
    (X : Matrix (R×A) (R×A) ℂ) (xp : X.PosSemidef) (xt : X.trace.re=1) :
    0≤referenceEntropyDeficit X xp := by
  let D := (depolarizeMap : Matrix A A ℂ→ₗ[ℂ]Matrix A A ℂ)
  have dp : (PPTChoi.choi D).PosSemidef := depolarize_choi_rational_ppt.1
  have u : D 1=1 := depolarize_bistock_actual.1
  have tp : ∀ X,(D X).trace=X.trace := depolarize_bistock_actual.2
  have h := complete_reference_entropy_unital D dp u tp X xp
  have eq : amplifiedEndo D X=marginalL X⊗ₖ((((Fintype.card A:ℝ)⁻¹:ℝ):ℂ)•1) := by
    change amplifiedEndo depolarizeMap X=_
    rw [amplifiedEndo_depolarizing_exact]
    simp
  have qp : (marginalL X⊗ₖ((((Fintype.card A:ℝ)⁻¹:ℝ):ℂ)•(1:Matrix A A ℂ))).PosSemidef := by
    rw [←eq]
    exact amplifiedEndo_pos _ dp _ xp
  have rt : (marginalL X).trace.re=1 := by simpa only [link_input_marginal_trace] using xt
  have E := spectral_entropy_uniform_product (marginalL X) (spectral_ref_marginal_psd X xp) rt qp
  have k := (vonNeumannSpectral_congr _ _ eq (amplifiedEndo_pos D dp X xp).1 qp.1).trans E
  rw [k] at h
  unfold referenceEntropyDeficit
  linarith

theorem FastResetThreshold.complete_reference_deficit {m : ℕ} {γ : ℝ}
    (W : FastResetThreshold m γ) (γ0 : 0≤γ) (t : ℝ) (ht : 0≤t)
    {R : Type} [Fintype R] [DecidableEq R]
    (X : Matrix (R×W.K) (R×W.K) ℂ) (xp : X.PosSemidef) (xt : X.trace.re=1)
    (yp : (amplifiedEndo (W.unitClock t) X).PosSemidef) :
    referenceEntropyDeficit (amplifiedEndo (W.unitClock t) X) yp≤
      Real.exp (-(γ*W.τ*t))*referenceEntropyDeficit X xp := by
  have τ0 : 0≤W.τ := by linarith [W.time_lo]
  let s := W.τ*t
  have s0 : 0≤s := mul_nonneg τ0 ht
  let u := Real.exp (-(γ*s))
  have u0 : 0≤u := Real.exp_nonneg _
  have u1 : u≤1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg γ0 s0))
  have h := complete_reference_entropy_deficit_contract (W.V s) (W.Vcp s s0)
    (W.Vbalance s).1 (W.Vbalance s).2 X xp xt u u0 u1 yp
  have e : γ*W.τ*t=γ*s := by dsimp [s]; ring
  rwa [e]

theorem finite_fast_reset_complete_deficit_and_close (m : ℕ) (hm : 2≤m)
    (a η : ℝ) (ap : 0≤a) (ηp : 0<η) :
    ∃ γ : ℝ, 0<γ ∧ ∃ W : FastResetThreshold m γ,
      (∃ d : ℝ,d<η ∧ ProjectiveDiamondLE (W.unitClock 1-depolarizeMap) d) ∧
      ∀ (R : Type) [Fintype R] [DecidableEq R] (t : ℝ), 0≤t →
        ∀ (X : Matrix (R×W.K) (R×W.K) ℂ) (xp : X.PosSemidef), X.trace.re=1 →
          ∀ yp : (amplifiedEndo (W.unitClock t) X).PosSemidef,
            referenceEntropyDeficit (amplifiedEndo (W.unitClock t) X) yp ≤
              Real.exp (-(a*t))*referenceEntropyDeficit X xp := by
  obtain ⟨γ,gp,W,w,close⟩ := finite_reset_clock_fast_and_close m hm a η ap ηp
  refine ⟨γ,gp,W,close,?_⟩
  intro R f d t ht X xp xt yp
  letI := f
  letI := d
  have le : Real.exp (-(γ*W.τ*t))≤Real.exp (-(a*t)) :=
    Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right w.le ht))
  exact (W.complete_reference_deficit gp.le t ht X xp xt yp).trans
    (mul_le_mul_of_nonneg_right le (referenceEntropyDeficit_nonneg X xp xt))

#print axioms finite_fast_reset_complete_deficit_and_close
end
end LeanSuite.PPTSlot
