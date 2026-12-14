import Suite.PrattResumeLabelCardCramerDyadicMain
import Suite.PrattResumeLabelDyadicGeneralReindex
import Suite.PrattResumeLabelCramerDyadicMain
import Suite.PrattResumeAttachHarmonic

namespace Pratt
open Filter
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 2400000

def prattLabelValidDivisorsCard (j : ℕ) (X : ℕ) : Finset ℕ :=
  (Finset.Icc 1 (2*X)).filter (fun d=>d.primeFactors.card≤j ∧
    (d:ℝ)≤(X:ℝ)*Real.exp (-Real.sqrt (Real.log (X:ℝ))))

def prattLabelDivisorExpectationCard (j : ℕ) (X : ℕ) (W : ℕ→ℝ) : ℝ :=
  (X:ℝ)*(∑ d∈prattLabelValidDivisorsCard j X,W d/(d.totient:ℝ))

def prattLabelDivisorBudgetCard (j : ℕ) (X : ℕ) (W : ℕ→ℝ) : ℝ :=
  ∑ d∈prattLabelValidDivisorsCard j X,|W d|/((d:ℝ)*Real.log ((X:ℝ)/(d:ℝ)))

/-- The full weighted Cramér comparison, for the original admissible
divisor support and signed coefficients. H is not used. -/
theorem pratt_label_weighted_cramer_main_card (j : ℕ) (A B : ℝ) (hA : 0<A) (hB : A+5≤B) :
    ∃ K : ℝ,0<K ∧ ∀ᶠ X : ℕ in atTop, let U := Real.log (X:ℝ)
    ∀ W : ℕ→ℝ, (∀ d,|W d|≤U^3) → (∀ d∉prattLabelValidDivisorsCard j X,W d=0) →
      |prattLabelDyadicAffineSum X W (prattLabelCramer (U^B))-prattLabelDivisorExpectationCard j X W|≤
        K*(X:ℝ)*U^(-A) := by
  obtain ⟨K,hK,HH⟩:=pratt_label_cramer_dyadic_main_card j (A+5) B (by linarith) (by linarith) hB
  have hLog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  refine ⟨2*K,hK.trans_le (by linarith),?_⟩
  filter_upwards [HH,hLog.eventually (eventually_ge_atTop (2:ℝ)),eventually_ge_atTop (1:ℕ)]
    with X HX hU hX
  dsimp only
  intro W hW hSupp
  let U := Real.log (X:ℝ)
  let D := prattLabelValidDivisorsCard j X
  let I := Finset.Icc 1 (2*X)
  let G (d : ℕ) := ∑ m∈I.filter (fun m=>X<d*m+1 ∧ d*m+1≤2*X),
    prattLabelCramer (U^B) (d*m+1)
  have hU₁ : 2≤U := hU
  have hUp : 0<U := by linarith
  have hXr : 0<(X:ℝ) := by exact_mod_cast hX
  have hWL :
      prattLabelDyadicAffineSum X W (prattLabelCramer (U^B))=∑ d∈D,W d*G d := by
    unfold prattLabelDyadicAffineSum
    simp only [←Finset.mul_sum]
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro d hd hD
    rw [hSupp d hD,zero_mul]
  rw [hWL]
  have hModel : prattLabelDivisorExpectationCard j X W=∑ d∈D,W d*((X:ℝ)/(d.totient:ℝ)) := by
    unfold prattLabelDivisorExpectationCard
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun _ _=>by ring)
  rw [hModel,←Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  have hHd (d : ℕ) (hd : d∈D) : 0<d ∧ d≤2*X := Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1
  have Hrow (d : ℕ) (hd : d∈D) :
      |W d*G d-W d*((X:ℝ)/(d.totient:ℝ))|≤(K*(X:ℝ)*U^(-A-2))*(1/(d:ℝ)) := by
    obtain ⟨hCrd,hCut⟩:=(Finset.mem_filter.mp hd).2
    have H := HX d (hHd d hd).1 hCut hCrd
    change |G d-(X:ℝ)/(d.totient:ℝ)|≤K*((X:ℝ)/(d:ℝ))*U^(-(A+5)) at H
    rw [←mul_sub,abs_mul]
    calc
      _ ≤ U^3*(K*((X:ℝ)/(d:ℝ))*U^(-(A+5))) := mul_le_mul (hW d) H (abs_nonneg _) (by positivity)
      _ = K*((X:ℝ)/(d:ℝ))*(U^3*U^(-(A+5))) := by ring
      _ = _ := by
        rw [←Real.rpow_natCast U 3,←Real.rpow_add hUp]
        norm_num only [Nat.cast_ofNat]
        rw [show (3:ℝ)+ -(A+5) = -A-2 by ring]
        ring
  have hH := pratt_harmonic_multipliers_le_log D (2*X) 1 (by norm_num) hHd
  rw [one_mul] at hH
  have hLog₂ := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
  have hLogX : 1+Real.log ((2*X:ℕ):ℝ)≤2*U := by
    rw [Nat.cast_mul,Nat.cast_ofNat,Real.log_mul (by norm_num) hXr.ne']
    change 1+(Real.log 2+U)≤2*U
    linarith only [hLog₂,hU₁]
  calc
    _ ≤ ∑ d∈D,(K*(X:ℝ)*U^(-A-2))*(1/(d:ℝ)) := Finset.sum_le_sum Hrow
    _ = (K*(X:ℝ)*U^(-A-2))*(∑ d∈D,1/(d:ℝ)) := (Finset.mul_sum _ _ _).symm
    _ ≤ (K*(X:ℝ)*U^(-A-2))*(2*U) :=
      mul_le_mul_of_nonneg_left (hH.trans hLogX) (by positivity)
    _ = (2*K)*(X:ℝ)*U^(-A-1) := by
      have E : U^(-A-2)*U=U^(-A-1) := by
        nth_rw 2 [←Real.rpow_one U]
        rw [←Real.rpow_add hUp,show -A-2+1=-A-1 by ring]
      calc
        _ = (2*K)*(X:ℝ)*(U^(-A-2)*U) := by ring
        _ = _ := by rw [E]
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith))
      (by positivity)

#print axioms pratt_label_weighted_cramer_main_card
end
end Pratt
