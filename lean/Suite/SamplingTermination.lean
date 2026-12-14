import Suite.SamplingProgress
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Iterating the exact contraction in FKS sampling §6, including the
logarithmic update bound and extraction of simultaneous marginal dominance.
The gain of each actual search-oracle step remains an explicit hypothesis. -/

namespace LeanSuite.SamplingProgress
open scoped BigOperators

variable {E : Type*} [Fintype E]

theorem contraction_exponential {S : ℕ → ℝ} {a C : ℝ} (N : ℕ)
    (ha : a ≤ 1) (hC : S 0 ≤ C) (hstep : ∀ j < N, S (j+1) ≤ (1-a)*S j) :
    S N ≤ (1-a)^N*C := by
  have h (j : ℕ) (hj : j ≤ N) : S j ≤ (1-a)^j*C := by
    induction j with
    | zero => simpa using hC
    | succ j ih =>
      calc
        _ ≤ (1-a)*S j := hstep j (by omega)
        _ ≤ (1-a)*((1-a)^j*C) := mul_le_mul_of_nonneg_left (ih (by omega)) (by linarith)
        _ = (1-a)^(j+1)*C := by rw [pow_succ]; ring
  exact h N le_rfl

theorem normSq_deficit_le (y v : E → ℝ) (g D n : ℝ)
    (hD : 0 ≤ D) (hn : (Fintype.card E : ℝ) ≤ n)
    (h : ∀ e, deficit y v g e ≤ D) :
    normSq (deficit y v g) ≤ n*D^2 := by
  calc
    _ ≤ ∑ _ : E, D^2 := Finset.sum_le_sum (fun e _ =>
      pow_le_pow_left₀ (le_max_right _ _) (h e) _)
    _ = (Fintype.card E : ℝ)*D^2 := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right hn (sq_nonneg _)

theorem stopping_of_normSq (y v : E → ℝ) {g : ℝ} (hg : 0 ≤ g)
    (h : normSq (deficit y v g) ≤ (g/2)^2) :
    ∀ e, y e+g/2 ≤ v e := by
  classical
  apply stopping_dominates
  intro e
  have he : (deficit y v g e)^2 ≤ normSq (deficit y v g) :=
    Finset.single_le_sum (fun f _ => sq_nonneg (deficit y v g f)) (Finset.mem_univ e)
  have hpos : 0 ≤ deficit y v g e := le_max_right _ _
  nlinarith [he.trans h]

/-- At or before N updates one reaches the exact stopping condition used in
the original paper. The cutoff is written as a logarithmic inequality on N,
avoiding any assumption about how the update rule behaves after it stops. -/
theorem nonadaptive_stops_by (y : E → ℝ) (v a : ℕ → E → ℝ) (D t : ℕ → ℝ)
    {g k n : ℝ} (N : ℕ)
    (hg : 0 < g) (hg1 : g ≤ 1) (hk : 0 < k) (hkn : k ≤ n)
    (hn : (Fintype.card E : ℝ) ≤ n)
    (hy : ∀ e, y e ≤ 1)
    (hv : ∀ j e, 0 ≤ v j e ∧ v j e ≤ 1)
    (ha : ∀ j e, 0 ≤ a j e ∧ a j e ≤ 1)
    (hD : ∀ j e, deficit y (v j) g e ≤ D j)
    (hupdate : ∀ j, g/2 < D j →
      v (j+1) = mix (v j) (a j) (t j) ∧
      k*D j/(2*n) ≤ t j ∧ t j ≤ k*D j/n ∧
      k*D j ≤ ∑ e, deficit y (v j) g e*(a j e-v j e))
    (hN : Real.log (16*n/g^2) ≤ (N : ℝ)*(k^2/(2*n^2))) :
    ∃ j ≤ N, D j ≤ g/2 ∨ normSq (deficit y (v j) g) ≤ (g/2)^2 := by
  let S (j : ℕ) := normSq (deficit y (v j) g)
  let r : ℝ := k^2/(2*n^2)
  have hn0 : 0 < n := hk.trans_le hkn
  have hr : r ≤ 1 := by
    dsimp [r]
    apply (div_le_iff₀ (show 0 < 2*n^2 by positivity)).mpr
    nlinarith [sq_nonneg n, mul_nonneg (sub_nonneg.mpr hkn) (show 0 ≤ n+k by positivity)]
  have hstart : S 0 ≤ 4*n := by
    have hd2 (e : E) : deficit y (v 0) g e ≤ 2 := by
      unfold deficit
      exact max_le (by linarith [hy e, (hv 0 e).1]) (by norm_num)
    have hh := normSq_deficit_le y (v 0) g 2 n (by norm_num) hn hd2
    dsimp [S]
    nlinarith only [hh]
  by_cases hstop : ∃ j ≤ N, D j ≤ g/2
  · obtain ⟨j,hj,hdj⟩ := hstop
    exact ⟨j,hj,Or.inl hdj⟩
  · have hstep (j : ℕ) (hj : j < N) : S (j+1) ≤ (1-r)*S j := by
      have hDj : g/2 < D j := lt_of_not_ge (fun h => hstop ⟨j,hj.le,h⟩)
      obtain ⟨hV,htl,hth,hprice⟩ := hupdate j hDj
      have hd0 : 0 ≤ D j := by linarith
      have ht0 : 0 ≤ t j := (by positivity : 0 ≤ k*D j/(2*n)).trans htl
      have hi := update_decreases y (v j) (a j) g (t j) k (D j) n (hv j) (ha j) ht0 hn hprice
      have hc := normSq_deficit_le y (v j) g (D j) n hd0 hn (hD j)
      have hi' : S (j+1) ≤ S j - 2*t j*k*D j+n*(t j)^2 := by
        dsimp [S]
        rw [hV]
        exact hi
      exact geometric_step hc hi' hn0 hk.le hd0 ht0 htl hth
    have hbound := contraction_exponential N hr hstart hstep
    have hexp : (1-r)^N ≤ Real.exp (-(N:ℝ)*r) := by
      have hbase : 1-r ≤ Real.exp (-r) := by linarith [Real.add_one_le_exp (-r)]
      have hpow := pow_le_pow_left₀ (sub_nonneg.mpr hr) hbase N
      rw [← Real.exp_nat_mul] at hpow
      simpa only [mul_neg, neg_mul] using hpow
    have hlink : 16*n/g^2 ≤ Real.exp ((N:ℝ)*r) :=
      (Real.log_le_iff_le_exp (by positivity)).mp hN
    have hg2 : 0 < g^2 := by positivity
    have hpos := Real.exp_pos ((N:ℝ)*r)
    have haux : Real.exp (-(N:ℝ)*r)*(4*n) ≤ (g/2)^2 := by
      rw [neg_mul, Real.exp_neg]
      have hh : 16*n ≤ Real.exp ((N:ℝ)*r) * g^2 := (div_le_iff₀ hg2).mp hlink
      rw [inv_mul_eq_div]
      apply (div_le_iff₀ hpos).mpr
      nlinarith only [hh]
    refine ⟨N,le_rfl,Or.inr ?_⟩
    exact hbound.trans ((mul_le_mul_of_nonneg_right hexp (by positivity)).trans haux)

/-- Whether stopping happened early or from the quantified contraction,
the resulting marginals have enough slack for exact rational thinning. -/
theorem nonadaptive_stop_dominates (y v : E → ℝ) {g D : ℝ} (hg : 0 ≤ g)
    (hD : ∀ e, deficit y v g e ≤ D)
    (h : D ≤ g/2 ∨ normSq (deficit y v g) ≤ (g/2)^2) :
    ∀ e, y e+g/2 ≤ v e := by
  rcases h with hd | hs
  · exact stopping_dominates y v g (fun e => (hD e).trans hd)
  · exact stopping_of_normSq y v hg hs

#print axioms nonadaptive_stops_by
#print axioms nonadaptive_stop_dominates
end LeanSuite.SamplingProgress
