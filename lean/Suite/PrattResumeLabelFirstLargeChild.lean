import Suite.PrattResumeLabelLargeScale
import Suite.PrattResumeLabelPairSource
import Suite.PrattResumeTotientHarmonic

namespace Pratt
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 3500000

/-- Literal upper-cutoff term in the source first-moment proof, with
no assumptions on the prime distribution or on the signs of f. -/
theorem pratt_label_first_moment_large_child :
    ∃ K : ℝ,0<K ∧ ∀ X : ℕ,256≤Real.log (X:ℝ) →
    ∀ f : ℕ→ℝ, (∀ q,q.Prime → |f q|≤Real.log (q:ℝ)) →
      |∑ p∈(Finset.Icc (X+1) (2*X)).filter Nat.Prime,
        ∑ q∈((p-1).divisors.filter (fun q=>q∉prattLabelSourceCutoff X ∧ q.Prime)),f q|≤
        K*(X:ℝ)/Real.sqrt (Real.log (X:ℝ)) := by
  obtain ⟨K,hK,HK⟩:=pratt_labels_prime_pairs_source
  refine ⟨16*K*Real.exp 1+8,by positivity,?_⟩
  intro X hU f hf
  let U := Real.log (X:ℝ)
  let s := Real.sqrt U
  let M := prattLabelLargeMultiplierCut X
  let I := Finset.Icc 1 M
  have hUp : 0<U := by change 256≤U at hU; linarith
  have hs : 0<s := Real.sqrt_pos.mpr hUp
  have hs2 : 2≤s := by
    have H := Real.sqrt_le_sqrt (show (2:ℝ)^2≤U by linarith)
    simpa only [Real.sqrt_sq (by norm_num : (0:ℝ)≤2)] using H
  have hSq : s^2=U := Real.sq_sqrt hUp.le
  obtain ⟨hX,hMp,hM,hMl,hMt,hSc⟩:=pratt_label_large_multiplier_scale X hU
  have hXp : 0<(X:ℝ) := by exact_mod_cast hX
  have hRow (b : ℕ) (hb : b∈I) : ((prattLabelAffinePairWindow X b).card:ℝ)≤
      (4*K*(X:ℝ)/U^2)*(1/(b.totient:ℝ))+2 := by
    obtain ⟨hb₀,hbM⟩ := Finset.mem_Icc.mp hb
    obtain ⟨hR₃,hRlog⟩ := hSc b hb₀ hbM
    let R := X/b
    let l := Real.log (R:ℝ)
    change U/2≤l at hRlog
    have hl : 0<l := by linarith
    have hb' : (0:ℝ)<b := by exact_mod_cast hb₀
    have hbT : (0:ℝ)<b.totient := by exact_mod_cast Nat.totient_pos.mpr hb₀
    have HH : ((prattLabelAffinePairWindow X b).card:ℝ)≤((prattLabelPrimePairDyad b R).card:ℝ)+2 := by
      exact_mod_cast pratt_label_pair_window_count X b hb₀
    have hR₀ : 0≤(R:ℝ) := Nat.cast_nonneg _
    have hR : (R:ℝ)≤(X:ℝ)/(b:ℝ) := (le_div_iff₀ hb').mpr (by
      change ((X/b:ℕ):ℝ)*b≤X
      exact_mod_cast Nat.div_mul_le_self X b)
    have hL : (U/2)^2≤l^2 := pow_le_pow_left₀ (by positivity) hRlog 2
    have hQ : (R:ℝ)/l^2≤((X:ℝ)/(b:ℝ))/(U/2)^2 :=
      (div_le_div_of_nonneg_left hR₀ (by positivity) hL).trans
        (div_le_div_of_nonneg_right hR (sq_nonneg _))
    refine HH.trans (add_le_add_right ((HK R b hR₃ hb₀).trans ?_) _)
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hQ hK.le)
      (div_nonneg hb'.le hbT.le)).trans_eq (by field_simp [hb'.ne',hbT.ne',hUp.ne']; ring)
  have hSum : (∑ b∈I,((prattLabelAffinePairWindow X b).card:ℝ))≤
      (4*K*(X:ℝ)/U^2)*(Real.exp 1*(2*s))+2*M := by
    have HT := pratt_totient_harmonic_upper M hMp
    have hEx : Real.exp 1*(1+Real.log (M:ℝ))≤Real.exp 1*(2*s) :=
      mul_le_mul_of_nonneg_left (by linarith only [hMl,hs2]) (Real.exp_pos _).le
    refine (Finset.sum_le_sum hRow).trans ?_
    rw [Finset.sum_add_distrib,←Finset.mul_sum]
    have HC : (∑ _b∈I,(2:ℝ))=2*M := by simp [I,Nat.card_Icc,mul_comm]
    rw [HC]
    exact add_le_add_right (mul_le_mul_of_nonneg_left (HT.trans hEx) (by positivity)) _
  have hMtail : (M:ℝ)≤2*(X:ℝ)/(U*s) := hMt
  have hBound : (∑ b∈I,((prattLabelAffinePairWindow X b).card:ℝ))≤
      (8*K*Real.exp 1+4)*(X:ℝ)/(U*s) := by
    refine hSum.trans ((add_le_add_left (mul_le_mul_of_nonneg_left hMtail
      (by norm_num : (0:ℝ)≤2)) _).trans_eq ?_)
    rw [←hSq]
    field_simp [hs.ne'] <;> ring
  have hL : Real.log ((2*X:ℕ):ℝ)≤2*U := by
    rw [Nat.cast_mul,Nat.cast_ofNat,Real.log_mul (by norm_num) hXp.ne']
    change Real.log 2+U≤2*U
    linarith [Real.log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)]
  refine (pratt_label_large_children_multiplier_sum X hX hM f hf).trans ?_
  have hNN : 0≤∑ b∈I,((prattLabelAffinePairWindow X b).card:ℝ) :=
    Finset.sum_nonneg (fun _ _=>by positivity)
  calc
    _ ≤ (2*U)*(∑ b∈I,((prattLabelAffinePairWindow X b).card:ℝ)) :=
      mul_le_mul_of_nonneg_right hL hNN
    _ ≤ (2*U)*((8*K*Real.exp 1+4)*(X:ℝ)/(U*s)) :=
      mul_le_mul_of_nonneg_left hBound (by positivity)
    _ = _ := by field_simp [hUp.ne',hs.ne'] <;> ring

#print axioms pratt_label_first_moment_large_child
end
end Pratt
