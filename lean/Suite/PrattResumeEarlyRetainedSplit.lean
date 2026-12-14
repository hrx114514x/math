import Suite.PrattResumeEarlyRetainedSavings
import Suite.PrattResumeEarlyRunFewAverage

namespace Pratt
open Set Classical
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 5500000

/-- Both branches of the true affine retained row, with a single dyadic
root count. The proof keeps all prefix primes on the rare/few branch. -/
theorem pratt_early_retained_affine_split
    (Q a b j : ℕ) (w : ℝ) (Good : ℕ→Prop)
    (hGate : PrattEarlyIntermediateGate Good)
    (hw : 1000000≤w) (hLog : Real.exp 1≤w)
    (hR : 8*Real.log w ≤ w^(1/128000:ℝ)) (hj : 0<j)
    (hQ : Real.exp (10000+Real.exp 2)≤(Q:ℝ))
    (hDim : 100000*((j+1:ℕ):ℝ)*Real.log (Real.log (Q:ℝ))≤Real.log (Q:ℝ))
    (hD : ((10000*Real.exp 12)*((j+1:ℕ):ℝ)*Real.log (Real.log (Q:ℝ)))/Real.log (Q:ℝ)
      ≤ w^(-(7/8:ℝ)))
    (ha : 0<a)
    (I : Finset ℕ) (hI : I ⊆ Finset.range Q)
    (W : ℕ→Finset (List ℕ))
    (hW : ∀ x∈I,∀ u∈W x,
      u ∈ prattEarlyRunWordsIn (prattEarlyRunSupport w) (prattEarlyRunStepIn w Good)
        j (a*(Q+1+x)+b) ∧
      ((u.prod*a:ℕ):ℝ)≤Real.exp ((Real.log (Q:ℝ))^3) ∧
      ((u.prod*(b+1):ℕ):ℝ)≤Real.exp ((Real.log (Q:ℝ))^3) ∧
      ∀ i : Fin (u.length+1),(readPrimePath (a*(Q+1+x)+b) (u.take i.val)).Prime) :
    (∑ x∈I,∑ u∈W x,prattEarlyDistinctWordWeight (fun m=>1/(m:ℝ)) u) ≤
      ((I.card:ℝ)+2*(Q:ℝ)*w^(-(1:ℝ)))*(w^(-(1/128000:ℝ)))^j := by
  let S := prattEarlyRunSupport w
  let T := prattEarlyRunStepIn w Good
  let R := 8*Real.log w
  let tiny := prattEarlyRunTiny w
  let d := j/1000
  let U := (w^(-(1/128000:ℝ)))^j
  let V (u : List ℕ) := prattEarlyDistinctWordWeight (fun m=>1/(m:ℝ)) u
  let Few (x : ℕ) := if x∈I then (W x).filter (fun u=>(u.filter (fun m=>!(tiny m))).length≤d) else ∅
  let Many (x : ℕ) := (W x).filter (fun u=> ¬(u.filter (fun m=>!(tiny m))).length≤d)
  have h1 : 1≤w := (by norm_num : (1:ℝ)≤1000000).trans hw
  have h0 := zero_lt_one.trans_le h1
  have hR0 : 0≤R := mul_nonneg (by norm_num) (Real.log_nonneg h1)
  obtain ⟨hFewR,hManyR⟩ := pratt_early_short_tilted_rows w hLog Good hGate
  have hMany (x : ℕ) (hx : x∈I) : (∑ u∈Many x,V u)≤U := by
    refine (pratt_early_run_many_non_tiny_bound S T tiny (w^(1/64:ℝ)) R ?_ hR0 hManyR
      j (a*(Q+1+x)+b) (d+1) (Many x) ?_ ?_).trans
      (pratt_early_retained_many_numeric w j h1 hR)
    · exact Real.one_le_rpow h1 (by norm_num)
    · exact fun u hu=>(hW x hx u (Finset.mem_filter.mp hu).1).1
    · intro u hu
      exact Nat.succ_le_of_lt (Nat.lt_of_not_ge (Finset.mem_filter.mp hu).2)
  have hA := pratt_early_run_few_non_tiny_average Q a b j d S tiny (w^2) R
    (one_le_pow₀ h1) hR0 hQ hDim ha
    (fun m hm=>(Finset.mem_Icc.mp hm).1) hFewR Few
  have hMem (q : ℕ) (u : List ℕ) (h : PrattEarlyRunAdmissible S T q u) :
      ∀ m∈u,m∈S := by
    induction u generalizing q with
    | nil => simp
    | cons m u ih =>
      intro k hk
      rcases List.mem_cons.mp hk with he|hm
      · exact he ▸ h.1
      · exact ih (m*q+1) h.2.2 k hm
  specialize hA (by
    intro x hx u hu
    by_cases hxi : x∈I
    · have hu' : u∈(W x).filter (fun u=>(u.filter (fun m=>!(tiny m))).length≤d) := by simpa [Few,hxi] using hu
      obtain ⟨huW,huD⟩ := Finset.mem_filter.mp hu'
      obtain ⟨hU,hLa,hLb,hP⟩ := hW x hxi u huW
      obtain ⟨hL,hAd⟩ := (pratt_early_run_words_in_mem S T j _ _).mp hU
      exact ⟨hL,hMem _ _ hAd,huD,hLa,hLb,hP⟩
    · simp [Few,hxi] at hu)
  have hLogQ : 1≤Real.log (Q:ℝ) := by
    have hq := Real.log_le_log (Real.exp_pos _) hQ
    rw [Real.log_exp] at hq
    have := Real.exp_pos 2
    linarith
  have hD0 : 0≤((10000*Real.exp 12)*((j+1:ℕ):ℝ)*Real.log (Real.log (Q:ℝ)))/
      Real.log (Q:ℝ) := div_nonneg (mul_nonneg (by positivity) (Real.log_nonneg hLogQ)) (by linarith)
  have hF : (∑ x∈I,∑ u∈Few x,V u)≤2*(Q:ℝ)*(w^(-(1:ℝ))*U) := by
    refine ((Finset.sum_le_sum_of_subset_of_nonneg hI (fun x _ _=>Finset.sum_nonneg
      (fun _ _=>pratt_early_distinct_word_weight_nonneg _ _ (fun _ _=>by positivity)))).trans hA).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (pratt_early_retained_few_numeric w _ j h1 hj hD0 hD hR) (by positivity)
  have hM : (∑ x∈I,∑ u∈Many x,V u)≤(I.card:ℝ)*U := by
    calc
      _ ≤ ∑ x∈I,U := Finset.sum_le_sum hMany
      _ = _ := by simp
  have hSplit (x : ℕ) (hx : x∈I) :
      (∑ u∈W x,V u)=(∑ u∈Few x,V u)+(∑ u∈Many x,V u) := by
    simp only [Few,hx,if_true,Many]
    exact (Finset.sum_filter_add_sum_filter_not (W x) _ _).symm
  rw [Finset.sum_congr rfl hSplit,Finset.sum_add_distrib]
  calc
   _ ≤ 2*(Q:ℝ)*(w^(-(1:ℝ))*U)+(I.card:ℝ)*U := add_le_add hF hM
   _ = _ := by dsimp [U]; ring

#print axioms pratt_early_retained_affine_split
end
end Pratt
