import Suite.PrattV40QuantitativeShiftedSmoothDomination
import Suite.PrattV40QuantitativeShiftedSmoothWordFactor
import Suite.PrattV40QuantitativeShiftedCheapEvent

namespace QuantitativePratt
open Classical
open scoped BigOperators ENNReal
noncomputable section

theorem source_fixed_start_shifted_block_bound
    (P S : Finset ℕ) (T n : ℕ) (hT : 2≤T)
    (H : ∀ p,p∈P ↔ p.Prime ∧ p≤T)
    (hP : ∀ p∈P,p.Prime) (hS : ∀ m∈S,2≤m) [Fintype (Pratt.PrattFKLState P)]
    (e A μ : ℝ) (he : 0<e) (he1 : e≤1) (hA : 0≤A) (hμ : 0≤μ)
    (b : Pratt.PrattFKLState P)
    (hCheap : (∑' v : SmoothHistory P hP n b,
      if sourceCappedWordCost A (smoothHistoryWord hP n b v)≤μ*n
      then smoothHistoryWeight hP n b v else 0)≤ENNReal.ofReal (Real.exp (-10))) :
    let C := (56/5:ℝ)*Real.exp (-e*Real.log T)/(Real.log T*e)
    let d := Real.exp (-e*μ*n)
    (∑ t : ShiftHistory P S hP n b,shiftWordWeight (1+e) (shiftHistoryWord hP n b t))≤
      ENNReal.ofReal (d+(1-d)*Real.exp (-10)) +
        (n:ℝ≥0∞)*ENNReal.ofReal (Real.exp C-1)*(ENNReal.ofReal (Real.exp C))^(n-1) := by
  intro C d
  have hd0 : 0≤d := Real.exp_nonneg _
  have hd1 : d≤1 := by
    dsimp [d]
    exact Real.exp_le_one_iff.mpr (by nlinarith [mul_nonneg (mul_nonneg he.le hμ) (Nat.cast_nonneg (α:=ℝ) n)])
  have hP₂ : 2∈P := (H 2).mpr ⟨Nat.prime_two,hT⟩
  let E (w : List ℕ) := sourceCappedWordCost A w≤μ*n
  let K (w : List ℕ) := if E w then 1 else ENNReal.ofReal d
  let W (v : SmoothHistory P hP n b) := smoothHistoryWord hP n b v
  let wt (v : SmoothHistory P hP n b) := smoothHistoryWeight hP n b v
  have HA (v : SmoothHistory P hP n b) (_ : ∀ m∈W v,m∈S) :
      shiftWordWeight (1+e) (W v)≤K (W v)*wt v := by
    rw [source_smooth_shiftWeight_factor P hP hP₂ e n b v]
    apply mul_le_mul_right'
    unfold K
    split
    · rw [←ENNReal.ofReal_one]
      apply ENNReal.ofReal_le_ofReal
      exact Real.exp_le_one_iff.mpr (by
        have h := (sourceCappedWordCost_nonneg A hA (W v)).trans (sourceCappedWordCost_le_log A (W v))
        exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr he.le) h)
    · rename_i hE
      have hCost : μ*n≤sourceFullWordLog (W v) :=
        (le_of_not_ge hE).trans (sourceCappedWordCost_le_log A (W v))
      apply ENNReal.ofReal_le_ofReal
      apply Real.exp_le_exp.mpr
      have HC := mul_le_mul_of_nonneg_left hCost he.le
      change -e*sourceFullWordLog (W v)≤-e*μ*n
      linarith
  have Hsmooth := source_shift_smooth_event_domination hP hS (1+e) n b K HA
  have hKE (v : SmoothHistory P hP n b) :
      K (W v)*wt v =
        ENNReal.ofReal d*wt v + ENNReal.ofReal (1-d)*(if E (W v) then wt v else 0) := by
    by_cases ht : E (W v)
    · simp only [K,ht,if_true,one_mul]
      rw [←add_mul,←ENNReal.ofReal_add hd0 (sub_nonneg.mpr hd1)]
      simp
    · simp [K,ht]
  have hSBound : (∑' v : SmoothHistory P hP n b,K (W v)*wt v)≤ENNReal.ofReal (d+(1-d)*Real.exp (-10)) := by
    simp_rw [hKE]
    rw [ENNReal.tsum_add,ENNReal.tsum_mul_left,ENNReal.tsum_mul_left]
    have hTot : (∑' v : SmoothHistory P hP n b,wt v)=1 := smoothHistoryLaw_total P hP n b
    rw [hTot,mul_one]
    refine (add_le_add_left (mul_le_mul_left' hCheap (ENNReal.ofReal (1-d))) _).trans_eq ?_
    have hdif : 0≤(1-d)*Real.exp (-10) := mul_nonneg (sub_nonneg.mpr hd1) (Real.exp_nonneg _)
    rw [←ENNReal.ofReal_mul (sub_nonneg.mpr hd1),←ENNReal.ofReal_add hd0 hdif]
  let U (t : ShiftHistory P S hP n b) := shiftHistoryWord hP n b t
  let z (t : ShiftHistory P S hP n b) := shiftWordWeight (1+e) (U t)
  let bad (m : ℕ) := ∃ p,p.Prime ∧ p∣m ∧ T<p
  have hEvery (t : ShiftHistory P S hP n b) :
      z t≤(if sourceWordSmooth P (U t) then z t else 0) +
        (if ∃ m∈U t,bad m then z t else 0) := by
    by_cases hSmo : sourceWordSmooth P (U t)
    · simp [hSmo]
    · have hPos (m : ℕ) (hm : m∈U t) : m≠0 := by
        have H := hS m (shiftHistoryWord_mem hP n b t m hm)
        omega
      have hbad : ∃ m∈U t,bad m := (source_word_not_smooth_iff P T H _ hPos).mp hSmo
      simp [hSmo,hbad]
  refine (Finset.sum_le_sum (fun t _=>hEvery t)).trans ?_
  rw [Finset.sum_add_distrib]
  exact add_le_add (Hsmooth.trans hSBound)
    (source_shifted_history_row_mass P S T hT H hP hS e he he1 n b).2

#print axioms source_fixed_start_shifted_block_bound
end
end QuantitativePratt
