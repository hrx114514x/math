import Suite.PrattResumePressureWordRankin
import Suite.PrattResumeLastException

namespace Pratt
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 1850000

theorem pratt_prime_word_prod_lower (q : ℕ) (w : List ℕ) :
    q*w.prod≤readPrimePath q w := by
  induction w generalizing q with
  | nil => simp [readPrimePath]
  | cons a w ih =>
    simp only [List.prod_cons,readPrimePath]
    have H := Nat.mul_le_mul_right w.prod (show a*q≤a*q+1 by omega)
    calc
      _ = (a*q)*w.prod := by ring
      _ ≤ (a*q+1)*w.prod := H
      _ ≤ _ := ih (a*q+1)

def prattGrowingTerminals (Q : ℕ) (W : Finset (List ℕ)) : Finset ℕ :=
  W.biUnion (fun w=>(prattGrowingPrimeStarts Q w).image (fun q=>readPrimePath q w))

/-- Literal reciprocal terminal count obtained from growth input U and
the multiplicative Rankin simplex bound. Endpoints are counted once,
and no additional probability/independence assumption is used. -/
theorem pratt_growing_tuple_terminal_rankin (H : PrattGrowingTupleU)
    (η : ℝ) (hη0 : 0<η) (hη1 : η<1) :
    ∃ Q₀ : ℕ, ∀ Q≥Q₀, 0<Q → ∀ j : ℕ, 1≤j →
      (j:ℝ)≤(1-η)*Real.log (Q:ℝ)/Real.log (Real.log (Q:ℝ)) →
      ∀ W : Finset (List ℕ), (∀ w∈W,w.length=j ∧ (∀ m∈w,2≤m) ∧ w.prod≤Q^2) →
      ∀ s : ℝ, 0<s →
      (∑ p∈prattGrowingTerminals Q W,1/(p:ℝ))≤
        (Real.log (Q:ℝ))^(-(1-η)*(j:ℝ))*((Q^2:ℕ):ℝ)^s*(1/s)^j := by
  classical
  obtain ⟨Q₀,hQ⟩:=H η hη0 hη1
  refine ⟨Q₀,?_⟩
  intro Q hQ0 hQp j hj hL W hW s hs
  let g (p : ℕ) := 1/(p:ℝ)
  let S (w : List ℕ) := prattGrowingPrimeStarts Q w
  let K := (Real.log (Q:ℝ))^(-(1-η)*(j:ℝ))
  have hQp' : 0<(Q:ℝ) := by exact_mod_cast hQp
  have Hrow (w : List ℕ) (hw : w∈W) :
      (∑ p∈(S w).image (fun q=>readPrimePath q w),g p)≤K*(1/(w.prod:ℝ)) := by
    obtain ⟨hEq,hP,hMax⟩:=hW w hw
    have hPos : 0<(w.prod:ℝ) := by exact_mod_cast pratt_word_product_positive w hP
    have HC := hQ Q hQ0 w (by omega) (by rwa [hEq]) hP hMax
    rw [hEq] at HC
    calc
      _ ≤ ∑ q∈S w,g (readPrimePath q w) :=
        Finset.sum_image_le_of_nonneg (fun p _=>by dsimp [g]; positivity)
      _ ≤ ∑ _q∈S w,1/((Q:ℝ)*(w.prod:ℝ)) := by
        apply Finset.sum_le_sum
        intro q hq
        have hqQ := (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).1
        have HH : Q*w.prod≤readPrimePath q w :=
          (Nat.mul_le_mul_right _ (by omega : Q≤q)).trans (pratt_prime_word_prod_lower q w)
        exact one_div_le_one_div_of_le (mul_pos hQp' hPos) (by exact_mod_cast HH)
      _ = ((S w).card:ℝ)*(1/((Q:ℝ)*(w.prod:ℝ))) := by simp
      _ ≤ ((Q:ℝ)*K)*(1/((Q:ℝ)*(w.prod:ℝ))) :=
        mul_le_mul_of_nonneg_right HC (by positivity)
      _ = (Q:ℝ)*K/((Q:ℝ)*(w.prod:ℝ)) := by ring
      _ = K/(w.prod:ℝ) := (div_eq_div_iff (mul_ne_zero hQp'.ne' hPos.ne') hPos.ne').mpr (by ring)
      _ = _ := by ring
  calc
    _ ≤ ∑ w∈W,∑ p∈(S w).image (fun q=>readPrimePath q w),g p :=
      pratt_biUnion_nonneg_sum _ _ _ (fun p=>by dsimp [g]; positivity)
    _ ≤ ∑ w∈W,K*(1/(w.prod:ℝ)) := Finset.sum_le_sum Hrow
    _ = K*(∑ w∈W,1/(w.prod:ℝ)) := by rw [Finset.mul_sum]
    _ ≤ K*(((Q^2:ℕ):ℝ)^s*(1/s)^j) :=
      mul_le_mul_of_nonneg_left (pratt_word_harmonic_Rankin (Q^2) j s hs W hW) (by positivity)
    _ = _ := by ring

#print axioms pratt_growing_tuple_terminal_rankin
end
end Pratt
