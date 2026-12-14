import Suite.PrattResumeEarlyRewardNet
import Suite.PrattResumeSparseDyadExclusionLimit

namespace Pratt
open scoped Topology
noncomputable section

def prattSparseHeightProfile (c : ℝ) : ℝ := max 0 (prattEarlyEulerProfile c)

theorem pratt_sparse_height_profile_continuous : Continuous prattSparseHeightProfile :=
  continuous_const.max pratt_early_profile_continuous

/-- The late high-path reward is clipped at e, and a single fixed
finite reward set implements the original optimum uniformly for
all c≥1, including arbitrarily large times. -/
theorem pratt_sparse_late_reward_net (ε : ℝ) (he : 0<ε) :
    ∃ Z : Finset ℝ, (∀ z∈Z,1≤z ∧ z≤Real.exp 1) ∧
      ∀ c : ℝ, 1≤c → ∃ z∈Z, prattEarlyTrial c z<prattSparseHeightProfile c+ε := by
  classical
  let R := Set.Icc (1:ℝ) (Real.exp 1)
  let U (z : R) := {c : ℝ | prattEarlyTrial c z.val<prattSparseHeightProfile c+ε}
  have hU (z : R) : IsOpen (U z) :=
    isOpen_lt (continuous_const.sub (continuous_id.mul continuous_const))
      (pratt_sparse_height_profile_continuous.add continuous_const)
  have hCover : R⊆⋃ z : R,U z := by
    intro c hc
    refine Set.mem_iUnion.mpr ⟨⟨c,hc⟩,?_⟩
    change prattEarlyTrial c c<prattSparseHeightProfile c+ε
    have H : prattEarlyTrial c c=prattEarlyEulerProfile c := (pratt_early_profile_eq c).symm
    rw [H,prattSparseHeightProfile]
    linarith [le_max_right (0:ℝ) (prattEarlyEulerProfile c)]
  obtain ⟨D,hD⟩ := isCompact_Icc.elim_finite_subcover U hU hCover
  let A := D.map (⟨Subtype.val,Subtype.val_injective⟩ : R↪ℝ)
  let Z := insert (Real.exp 1) A
  have he1 : 1≤Real.exp 1 := Real.one_le_exp_iff.mpr (by norm_num)
  refine ⟨Z,?_,?_⟩
  · intro z hz
    rcases Finset.mem_insert.mp hz with rfl|hz
    · exact ⟨he1,le_rfl⟩
    obtain ⟨x,_,rfl⟩ := Finset.mem_map.mp hz
    exact x.property
  · intro c hc
    by_cases hce : c≤Real.exp 1
    · obtain ⟨z,hz⟩ := Set.mem_iUnion.mp (hD ⟨hc,hce⟩)
      obtain ⟨hzD,h⟩ := Set.mem_iUnion.mp hz
      exact ⟨z.val,Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨z,hzD,rfl⟩),h⟩
    · refine ⟨Real.exp 1,Finset.mem_insert_self _ _,?_⟩
      rw [prattEarlyTrial,Real.log_exp,mul_one,prattSparseHeightProfile]
      have H : 0≤max 0 (prattEarlyEulerProfile c) := le_max_left _ _
      linarith [le_of_not_ge hce]

/-- An actual exponential path-count budget for every selected reward
turns into the clipped late Carmichael logarithmic profile bound.
All source error terms have the same joint event, represented by the
one universal hypothesis for the fixed finite Z. -/
theorem pratt_sparse_late_profile_from_reward_net (ε : ℝ) (he : 0<ε) :
    ∃ Z : Finset ℝ, (∀ z∈Z,1≤z ∧ z≤Real.exp 1) ∧
    ∀ k T ℓ ν τ A b : ℝ, 0<T → T≤k → 0≤τ → 0≤b →
      0≤A → A≤Real.exp (ε*T) → 0≤ℓ → ℓ≤ε → 0≤ν → ν≤ε → τ≤ε →
      3≤ε*T → Real.log 4≤ε*T →
      (∀ z∈Z, b≤1+Real.exp (ℓ*T)+Real.exp (ν*T)+
        A*Real.exp ((z+2*ν)*T)*z^(-k+4*τ*T+3)) →
      Real.log b/T≤prattSparseHeightProfile (k/T)+10*ε := by
  obtain ⟨Z,hZ,hNet⟩ := pratt_sparse_late_reward_net ε he
  refine ⟨Z,hZ,?_⟩
  intro k T ℓ ν τ A b t0 tk τ0 b0 A0 hA ℓ0 hℓ ν0 hν hτ c3 c4 H
  let c := k/T
  let B := prattSparseHeightProfile c
  have c1 : 1≤c := (le_div_iff₀ t0).mpr (by simpa only [one_mul] using tk)
  obtain ⟨z,hz,hOpt⟩ := hNet c c1
  have zz := hZ z hz
  have z0 : 0<z := by linarith [zz.1]
  have zl : 0≤Real.log z := Real.log_nonneg zz.1
  have zh : Real.log z≤1 := by simpa only [Real.log_exp] using Real.log_le_log z0 zz.2
  have B0 : 0≤B := le_max_left _ _
  have m := mul_le_mul_of_nonneg_right hOpt.le t0.le
  have h0 : -(k)+4*τ*T+3 = -c*T+4*τ*T+3 := by
    have e : c*T=k := div_mul_cancel₀ _ t0.ne'
    linarith
  have hU := mul_le_mul_of_nonneg_right zh (by positivity : 0≤4*τ*T+3)
  have M : ε*T+(z+2*ν)*T+Real.log z*(-k+4*τ*T+3)≤(B+9*ε)*T := by
    rw [h0]
    have E1 := mul_le_mul_of_nonneg_right hν t0.le
    have E2 := mul_le_mul_of_nonneg_right hτ t0.le
    unfold prattEarlyTrial at m
    change (z-c*Real.log z)*T≤(B+ε)*T at m
    nlinarith only [m,E1,E2,hU,c3]
  let K := Real.exp ((B+9*ε)*T)
  have hTerm :
      A*Real.exp ((z+2*ν)*T)*z^(-k+4*τ*T+3)≤K := by
    rw [Real.rpow_def_of_pos z0]
    calc
      _≤Real.exp (ε*T)*Real.exp ((z+2*ν)*T)*Real.exp (Real.log z*(-k+4*τ*T+3)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hA (Real.exp_pos _).le) (Real.exp_pos _).le
      _≤_ := by rw [←Real.exp_add,←Real.exp_add]; exact Real.exp_le_exp.mpr M
  have h1 : 1≤K := Real.one_le_exp_iff.mpr (by positivity)
  have lK : Real.exp (ℓ*T)≤K := Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (by linarith) t0.le)
  have nK : Real.exp (ν*T)≤K := Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (by linarith) t0.le)
  have Hb := H z hz
  have bb : b≤4*K := by linarith [hTerm,h1,lK,nK]
  by_cases bn : b=0
  · simp only [bn,Real.log_zero,zero_div]
    change 0≤B+10*ε
    positivity
  have q := Real.log_le_log (lt_of_le_of_ne b0 (Ne.symm bn)) bb
  rw [Real.log_mul (by norm_num : (4:ℝ)≠0) (Real.exp_ne_zero _),Real.log_exp] at q
  apply (div_le_iff₀ t0).mpr
  change Real.log b≤(B+10*ε)*T
  linarith

#print axioms pratt_sparse_late_reward_net
#print axioms pratt_sparse_late_profile_from_reward_net
end
end Pratt
