import Suite.PrattResumeHeightAbsorbLosses

namespace Pratt
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 1500000

theorem pratt_reciprocal_le_tilted_mass (σ M : ℕ) (S : Finset ℕ)
    (hS : ∀ p∈S,2≤p ∧ p≤M) :
    (∑ p∈S,1/(p:ℝ))≤(Real.log (M:ℝ))^σ*(∑ p∈S,prattLogWeight σ p) := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro p hp
  obtain ⟨hp₁,hpM⟩:=hS p hp
  have hpp : 0<(p:ℝ) := by exact_mod_cast (by omega : 0<p)
  have hp1 : 1<(p:ℝ) := by exact_mod_cast (by omega : 1<p)
  have hL := Real.log_pos hp1
  have hlog : Real.log (p:ℝ)≤Real.log (M:ℝ) := Real.log_le_log hpp (by exact_mod_cast hpM)
  have hP := pow_le_pow_left₀ hL.le hlog σ
  have hW : 0≤prattLogWeight σ p := by unfold prattLogWeight; positivity
  calc
    _ = (Real.log (p:ℝ))^σ*prattLogWeight σ p := by
      unfold prattLogWeight
      have hn := (pow_pos hL σ).ne'
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right hP hW

theorem pratt_log_tilted_mass_nonneg (σ : ℕ) (q : ℕ) : 0≤prattLogWeight σ q := by
  have h : 0≤Real.log (q:ℝ) := by
    by_cases hq : q=0
    · simp [hq]
    · exact Real.log_nonneg (by exact_mod_cast (show 1≤q by omega))
  unfold prattLogWeight
  positivity

/-- On actual finite endpoint sets, once the two weighted exceptional
budgets have been supplied by path propagation, both the source count
bound and the reciprocal bound used by Carmichael follow simultaneously. -/
theorem pratt_actual_endpoint_numeric (σ M J : ℕ) (Endpoints E G : Finset ℕ)
    (D c C t K : ℝ)
    (hM : 2≤M)
    (hL : 1≤Real.log (M:ℝ)) (hD : 0<D) (hK : 0≤K) (ht : 1≤t)
    (hJ : C*Real.log (Real.log (M:ℝ))≤J)
    (hEparam : D+σ+3≤c*C/4) (hGparam : D+σ+3≤C*Real.log t)
    (hP : ∀ p∈Endpoints,2≤p ∧ p≤M)
    (hCover : Endpoints⊆E∪G)
    (hE : let L:=Real.log (M:ℝ); let T:=Real.log L
      (∑ q∈E,prattLogWeight σ q)≤
        (1+2*L^(1/2:ℝ)*(1+L))*(K*L*Real.exp (-(c*C/4)*T)))
    (hG : let L:=Real.log (M:ℝ);
      (∑ q∈G,prattLogWeight σ q)≤2*L^(1/2:ℝ)*(1+L)/t^J) :
    (Endpoints.card:ℝ)≤(M:ℝ)*((5*K+4)/(Real.log (M:ℝ))^D) ∧
      (∑ p∈Endpoints,1/(p:ℝ))≤(5*K+4)/(Real.log (M:ℝ))^D := by
  classical
  let L := Real.log (M:ℝ)
  let T := Real.log L
  let w := prattLogWeight σ
  have hw := pratt_log_tilted_mass_nonneg σ
  have hU : (∑ p∈E∪G,w p)≤(∑ p∈E,w p)+(∑ p∈G,w p) := by
    have H : (∑ p∈E∪G,w p)+(∑ p∈E∩G,w p)=(∑ p∈E,w p)+(∑ p∈G,w p) :=
      Finset.sum_union_inter
    have hN : 0≤∑ p∈E∩G,w p := Finset.sum_nonneg (fun q _=>hw q)
    linarith only [H,hN]
  have hW : (∑ p∈Endpoints,w p)≤
      (1+2*L^(1/2:ℝ)*(1+L))*(K*L*Real.exp (-(c*C/4)*T))+
        2*L^(1/2:ℝ)*(1+L)/t^J :=
    ((Finset.sum_le_sum_of_subset_of_nonneg hCover (fun q _ _=>hw q)).trans hU).trans
      (add_le_add hE hG)
  have HD := pratt_two_endpoint_masses_absorb σ L D T c C t K J hL rfl hD hK ht hJ hEparam hGparam
  have he := (mul_le_mul_of_nonneg_left hW (show 0≤L^σ by positivity)).trans HD
  refine ⟨?_,(pratt_reciprocal_le_tilted_mass σ M Endpoints hP).trans he⟩
  calc
    _ ≤ ((M:ℝ)*L^σ)*(∑ p∈Endpoints,w p) := pratt_log_weight_lower_count σ M Endpoints hM hP
    _ = (M:ℝ)*(L^σ*(∑ p∈Endpoints,w p)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left he (by positivity)

#print axioms pratt_actual_endpoint_numeric
end
end Pratt
