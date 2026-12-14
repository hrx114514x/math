import Suite.PrattResumeLabelCardDyadicUnmarked
import Suite.PrattResumeLabelCardWeightedCramerMain
import Suite.PrattResumeLabelDyadicUnmarked
import Suite.PrattResumeLabelWeightedCramerMain
import Suite.PrattResumeLabelMarkSplitAssembly

namespace Pratt
open Filter
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 2800000

/-- Signed original-weight discrepancy of the true unmarked portion;
the refined s_d denominator survives summation. -/
theorem pratt_label_weighted_unmarked_card (j : ℕ) (C θ κ a B : ℝ) (k : ℕ)
    (hC : 2≤C) (hκ : 0<κ) (hκθ : κ<θ) (hθ : θ<1/2) (ha : 0<a) (hB : 1≤B)
    (hγ : a<(θ-κ)*Real.log C/Real.log (8*C)) :
    ∃ K : ℝ,0<K ∧ ∀ᶠ X : ℕ in atTop, let U := Real.log (X:ℝ)
    ∀ W : ℕ→ℝ, (∀ d∉prattLabelValidDivisorsCard j X,W d=0) →
    |∑ d∈Finset.Icc 1 (2*X),∑ m∈prattLabelUnmarkedCofactors X d C θ κ k,
      W d*(prattLabelPrimeMangoldt (d*m+1)-prattLabelCramer (U^B) (d*m+1))|≤
      K*(X:ℝ)*U^(1-a)*prattLabelDivisorBudgetCard j X W := by
  obtain ⟨K,hK,HH⟩ := pratt_label_dyadic_unmarked_card j C θ κ a B k hC hκ hκθ hθ ha hB hγ
  have hLog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  refine ⟨3*K,by positivity,?_⟩
  filter_upwards [HH,hLog.eventually (eventually_ge_atTop (2:ℝ)),eventually_ge_atTop (1:ℕ)]
    with X HX hU hX
  dsimp only
  intro W hSupp
  let U := Real.log (X:ℝ)
  let D := prattLabelValidDivisorsCard j X
  let I := Finset.Icc 1 (2*X)
  let E (d : ℕ) := prattLabelUnmarkedCofactors X d C θ κ k
  let P (d : ℕ) := ∑ m∈E d,prattLabelPrimeMangoldt (d*m+1)
  let M (d : ℕ) := ∑ m∈E d,prattLabelCramer (U^B) (d*m+1)
  change 2≤U at hU
  have hUp : 0<U := by linarith
  have hw : 2≤U^B := (show 2≤U from hU).trans
    (by simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by linarith : 1≤U) hB)
  have hXp : 0<(X:ℝ) := by exact_mod_cast hX
  have hL₂ := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
  have hLogN : Real.log ((2*X:ℕ):ℝ)≤2*U := by
    rw [Nat.cast_mul,Nat.cast_ofNat,Real.log_mul (by norm_num) hXp.ne']
    change Real.log 2+U≤2*U
    linarith
  have hSide (d : ℕ) (hd : d∈D) :
      0<P d+1 ∧ P d+M d≤(3*K)*((X:ℝ)/d)*U^(1-a)/Real.log ((X:ℝ)/d) := by
    obtain ⟨hI,hCard,hCut⟩:=Finset.mem_filter.mp hd
    have hPos : 0<d := (Finset.mem_Icc.mp hI).1
    obtain ⟨H₁,H₂⟩:=HX d hPos hCut hCard
    let s := Real.log ((X:ℝ)/d)
    change (((E d).filter (fun m=>(d*m+1).Prime)).card:ℝ)≤K*((X:ℝ)/d)*U^(-a)/s at H₁
    change M d/U≤K*((X:ℝ)/d)*U^(-a)/s at H₂
    have hPnn (n : ℕ) : 0≤prattLabelPrimeMangoldt n := by
      unfold prattLabelPrimeMangoldt
      split
      · rename_i H
        exact Real.log_nonneg (by exact_mod_cast H.one_lt.le)
      · exact le_rfl
    have HM₀ : 0≤M d := Finset.sum_nonneg (fun m _=>(pratt_label_cramer_bound _ hw _).1)
    have Hlog : P d≤(2*U)*((E d).filter (fun m=>(d*m+1).Prime)).card := by
      unfold P prattLabelPrimeMangoldt
      rw [←Finset.sum_filter]
      calc
        _ ≤ ∑ _m∈(E d).filter (fun m=>(d*m+1).Prime),2*U := by
          apply Finset.sum_le_sum
          intro m hm
          have Hm := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hm).1).1).2.2
          exact (Real.log_le_log (by positivity) (by exact_mod_cast Hm :
            ((d*m+1:ℕ):ℝ)≤((2*X:ℕ):ℝ))).trans hLogN
        _ = _ := by simp [mul_comm]
    have HP := Hlog.trans (mul_le_mul_of_nonneg_left H₁ (by positivity))
    have HM := (div_le_iff₀ hUp).mp H₂
    refine ⟨by have H : 0≤P d := Finset.sum_nonneg (fun _ _=>hPnn _); linarith,?_⟩
    refine (add_le_add HP HM).trans_eq ?_
    have Hpow : U*U^(-a)=U^(1-a) := by
      nth_rw 1 [←Real.rpow_one U]
      rw [←Real.rpow_add hUp, ← sub_eq_add_neg]
    calc
      _ = (3*K)*((X:ℝ)/d)*(U*U^(-a))/s := by ring
      _ = _ := by rw [Hpow]
  have hEq :
      (∑ d∈I,∑ m∈E d,W d*(prattLabelPrimeMangoldt (d*m+1)-prattLabelCramer (U^B) (d*m+1)))=
        ∑ d∈D,W d*(P d-M d) := by
    rw [show (∑ d∈I,∑ m∈E d,W d*(prattLabelPrimeMangoldt (d*m+1)-prattLabelCramer (U^B) (d*m+1)))=
      (∑ d∈I,W d*(P d-M d)) by simp only [P,M,Finset.sum_sub_distrib,Finset.mul_sum,mul_sub]]
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro d hd H
    rw [hSupp d H,zero_mul]
  rw [hEq]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  unfold prattLabelDivisorBudgetCard
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro d hd
  rw [abs_mul]
  have HA : 0≤P d := Finset.sum_nonneg (fun m _=>by
    unfold prattLabelPrimeMangoldt
    split
    · rename_i H
      exact Real.log_nonneg (by exact_mod_cast H.one_lt.le)
    · exact le_rfl)
  have HB : 0≤M d := Finset.sum_nonneg (fun m _=>(pratt_label_cramer_bound _ hw _).1)
  have H := (abs_sub (P d) (M d))
  rw [abs_of_nonneg HA,abs_of_nonneg HB] at H
  exact (mul_le_mul_of_nonneg_left (H.trans (hSide d hd).2) (abs_nonneg _)).trans_eq (by ring)

#print axioms pratt_label_weighted_unmarked_card
end
end Pratt
