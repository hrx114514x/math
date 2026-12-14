import Suite.PrattResumeLabelRenewalMass
import Suite.PrattResumeLabelCenteredInteriorComponents
import Suite.PrattResumeLabelCenteredBaseMoment
namespace Pratt
open scoped BigOperators Classical
noncomputable section

theorem pratt_label_interior_denom (X d : ℕ) (hd : d∈prattLabelSourceCutoff X)
    (hU : 4≤Real.log (X:ℝ)) :
    let U := Real.log (X:ℝ)
    0<d ∧ (d:ℝ)≤X ∧ 2≤U-Real.log (d:ℝ) ∧
      Real.log ((X:ℝ)/(d:ℝ))=U-Real.log (d:ℝ) := by
  dsimp only
  let U := Real.log (X:ℝ)
  have hU₀ : 0<U := by change 4≤U at hU; linarith
  have hX : 0<(X:ℝ) := by
    by_contra! h
    have he : (X:ℝ)=0 := le_antisymm h (Nat.cast_nonneg _)
    rw [he,Real.log_zero] at hU
    norm_num at hU
  obtain ⟨hd₀,hdN⟩:=Finset.mem_Icc.mp hd
  have hdR : 0<(d:ℝ) := by exact_mod_cast hd₀
  have hBound := (Nat.le_floor_iff (show 0≤(X:ℝ)*Real.exp (-Real.sqrt U) by positivity)).mp hdN
  have hs : 2≤Real.sqrt U := by
    rw [Real.le_sqrt (by norm_num) hU₀.le]
    change 4≤U at hU
    norm_num at *
    exact hU
  have hE : Real.exp (-Real.sqrt U)≤1 := Real.exp_le_one_iff.mpr (by linarith)
  have ht := Real.log_le_log hdR hBound
  rw [Real.log_mul hX.ne' (Real.exp_pos _).ne',Real.log_exp] at ht
  refine ⟨hd₀,hBound.trans ((mul_le_mul_of_nonneg_left hE hX.le).trans_eq (mul_one _)),?_,?_⟩
  · change Real.log (d:ℝ)≤U-Real.sqrt U at ht
    linarith
  · exact Real.log_div hX.ne' hdR.ne'

theorem pratt_label_interior_base_is_prefix (X : ℕ) (hX : 0<X) :
    prattLabelInteriorBasePrimes X = prattLabelExpPrimeCut (Real.log (2*(X:ℝ))) := by
  unfold prattLabelInteriorBasePrimes prattLabelExpPrimeCut
  rw [Real.exp_log (by positivity)]
  norm_cast
  rw [Nat.floor_natCast]

theorem pratt_label_interior_totient (q r : ℕ) (hq : q.Prime) (hr : r.Prime)
    (hne : q≠r) : (((q*r).totient:ℕ):ℝ)=((q:ℝ)-1)*((r:ℝ)-1) := by
  rw [Nat.totient_mul ((Nat.coprime_primes hq hr).mpr hne),Nat.totient_prime hq,Nat.totient_prime hr,
    Nat.cast_mul,Nat.cast_sub hq.one_lt.le,Nat.cast_sub hr.one_lt.le,Nat.cast_one]

#print axioms pratt_label_interior_denom
#print axioms pratt_label_interior_base_is_prefix
#print axioms pratt_label_interior_totient
end
end Pratt
