import Suite.PrattResumeEarlyRunTiltBounds
import Suite.PrattResumeEarlyRunWordCount

namespace Pratt
open Set Classical
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 6500000

/-- True high-dimensional sieve averaged over the few-non-tiny word
family. The root is a*(Q+1+x)+b: this handles both q start and m*q+1
start directly, with every successive affine prime form in the test. -/
theorem pratt_early_run_few_non_tiny_average
    (Q a b j d : ℕ) (S : Finset ℕ) (tiny : ℕ→Bool) (lam R : ℝ)
    (hlam : 1≤lam) (hR : 0≤R)
    (hQ : Real.exp (10000+Real.exp 2)≤(Q:ℝ))
    (hDim : 100000*((j+1:ℕ):ℝ)*Real.log (Real.log (Q:ℝ))≤Real.log (Q:ℝ))
    (ha : 0<a) (hS : ∀ m∈S,2≤m)
    (hRow : (∑ m∈S,prattEarlyTiltedMultiplier tiny lam⁻¹ m)≤R)
    (W : ℕ→Finset (List ℕ))
    (hW : ∀ x<Q,∀ w∈W x, w.length=j ∧ (∀ m∈w,m∈S) ∧
      (w.filter (fun m=>!(tiny m))).length≤d ∧
      ((w.prod*a:ℕ):ℝ)≤Real.exp ((Real.log (Q:ℝ))^3) ∧
      ((w.prod*(b+1):ℕ):ℝ)≤Real.exp ((Real.log (Q:ℝ))^3) ∧
      ∀ i : Fin (w.length+1),(readPrimePath (a*(Q+1+x)+b) (w.take i.val)).Prime) :
    (∑ x∈Finset.range Q,∑ w∈W x,prattEarlyDistinctWordWeight (fun m=>1/(m:ℝ)) w)≤
      (2*(Q:ℝ)*(((10000*Real.exp 12)*((j+1:ℕ):ℝ)*Real.log (Real.log (Q:ℝ)))/
        Real.log (Q:ℝ))^(j+1))*(R^j*lam^d) := by
  let U := (Finset.range Q).biUnion W
  let f := fun m : ℕ=>1/(m:ℝ)
  let g (w : List ℕ) := prattEarlyDistinctWordWeight f w
  let D := (((10000*Real.exp 12)*((j+1:ℕ):ℝ)*Real.log (Real.log (Q:ℝ)))/
        Real.log (Q:ℝ))
  have hg (w : List ℕ) : 0≤g w := pratt_early_distinct_word_weight_nonneg _ _ (fun _ _=>by positivity)
  have hSwap (x : ℕ) (hx : x∈Finset.range Q) :
      (∑ w∈W x,g w)=∑ w∈U,if w∈W x then g w else 0 := by
    rw [←Finset.sum_filter]
    congr 1
    exact (Finset.filter_mem_eq_inter.trans
      (Finset.inter_eq_right.mpr (fun w hw=>Finset.mem_biUnion.mpr ⟨x,hx,hw⟩))).symm
  have hU (w : List ℕ) (hw : w∈U) : ∃ x<Q,w∈W x := by
    obtain ⟨x,hx,hw⟩ := Finset.mem_biUnion.mp hw
    exact ⟨x,Finset.mem_range.mp hx,hw⟩
  have hRun (q : ℕ) (w : List ℕ) :
      (∀ m∈w,m∈S) → PrattEarlyRunAdmissible S (fun _ _=>True) q w := by
    induction w generalizing q with
    | nil => exact fun _=>True.intro
    | cons m w ih =>
      intro H
      exact ⟨H m List.mem_cons_self,True.intro,
        ih (m*q+1) (fun m hm=>H m (List.mem_cons_of_mem _ hm))⟩
  have hU' : U⊆prattEarlyRunWordsIn S (fun _ _=>True) j 0 := by
    intro w hw
    obtain ⟨x,hx,hw⟩ := hU w hw
    exact (pratt_early_run_words_in_mem _ _ _ _ _).mpr
      ⟨(hW x hx w hw).1,hRun 0 w (hW x hx w hw).2.1⟩
  have hFew := pratt_early_run_few_non_tiny_bound S (fun _ _=>True) tiny lam R hlam hR
    (fun q=>by simpa using hRow) j 0 d U hU'
    (fun w hw=>by obtain ⟨x,hx,hw⟩ := hU w hw; exact (hW x hx w hw).2.2.1)
  calc
    _ = ∑ x∈Finset.range Q,∑ w∈U,if w∈W x then g w else 0 := Finset.sum_congr rfl hSwap
    _ = ∑ w∈U,∑ x∈Finset.range Q,if w∈W x then g w else 0 := Finset.sum_comm
    _ ≤ ∑ w∈U,(2*(Q:ℝ)*D^(j+1))*g w := by
      apply Finset.sum_le_sum
      intro w hw
      obtain ⟨x,hx,hw'⟩ := hU w hw
      obtain ⟨hL,hWS,hFew,hC₁,hC₂,hP⟩ := hW x hx w hw'
      have hCount := pratt_early_run_word_count Q a b w hQ (by rwa [hL]) ha (fun m hm=>hS m (hWS m hm))
        hC₁ hC₂
      let P (x : ℕ) := ∀ i : Fin (w.length+1),(readPrimePath (a*(Q+1+x)+b) (w.take i.val)).Prime
      have H :
          (∑ x∈Finset.range Q,if w∈W x then g w else 0)≤
          (∑ x∈Finset.range Q,if P x then (1:ℝ) else 0)*g w := by
        rw [Finset.sum_mul]
        apply Finset.sum_le_sum
        intro x hx
        by_cases hxw : w∈W x
        · have HH : P x := (hW x (Finset.mem_range.mp hx) w hxw).2.2.2.2.2
          rw [if_pos hxw,if_pos HH,one_mul]
        · rw [if_neg hxw]
          split_ifs <;> simp [hg w]
      have hCount' : (∑ x∈Finset.range Q,if P x then (1:ℝ) else 0)≤2*(Q:ℝ)*D^(j+1) :=
        hCount.trans_eq (by rw [hL])
      exact H.trans (mul_le_mul_of_nonneg_right hCount' (hg w))
    _ = (2*(Q:ℝ)*D^(j+1))*(∑ w∈U,g w) := by rw [Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left hFew (by
      have hU := (pratt_ap_large_Q_log_conditions Q hQ).2.1
      have hQ1 : (1:ℝ)<Q := (Real.one_lt_exp_iff.mpr (by positivity)).trans_le hQ
      have hL := Real.log_pos hQ1
      have hU' : 0≤Real.log (Real.log (Q:ℝ)) := by linarith only [hU]
      dsimp only [D]
      positivity)

#print axioms pratt_early_run_few_non_tiny_average
end
end Pratt
