import Suite.PrattV40QuantitativeSourceLiteralLowerHistoryMoment
import Suite.PrattV40QuantitativeHistoryPrefixImage
import Suite.PrattV40QuantitativeActualRawClock
import Suite.PrattV40QuantitativeActualSourceMultiRowGap

namespace QuantitativePratt
open Classical Filter
open scoped BigOperators ENNReal
noncomputable section

def sourceLiteralPrefixLength (n : ℕ) : ℕ := 4*n
def sourceLiteralBurnLength (n : ℕ) : ℕ := ⌈10*Real.log (n:ℝ)⌉₊
def sourceLiteralProbeLength (n : ℕ) : ℕ := ⌊Real.log (n:ℝ)⌋₊
def sourceLiteralLength (n : ℕ) : ℕ := sourceLiteralPrefixLength n + sourceLiteralBurnLength n +
  sourceLiteralProbeLength n

def sourceLiteralLightWord (n : ℕ) (eta : ℝ) (w : List ℕ) : Prop :=
  let a := w.take (sourceLiteralPrefixLength n)
  let b := w.drop (sourceLiteralPrefixLength n)
  sourceFullWordLog a ≤ (n:ℝ)^2 ∧
    (a.map (sourceBandCost n)).sum ≤ eta*n ∧
    sourceFullWordLog b ≤ (Real.log n)^2 ∧
    (b.map (sourceBandCost n)).sum ≤ eta*Real.log n

theorem source_stage_block_length_one (n : ℕ) : sourceStageBlockLength n 1=sourceLiteralLength n := by
  unfold sourceStageBlockLength sourceLiteralLength sourceLiteralPrefixLength
    sourceLiteralBurnLength sourceLiteralProbeLength sourceMultiPrefixLength
  norm_num
  exact_mod_cast (Nat.ceil_natCast (R:=ℝ) (4*n))

theorem source_positive_word_band_eq (n : ℕ) (w : List ℕ)
    (hm : ∀ m ∈ w, 2 ≤ m) (hW : sourceFullWordLog w≤(n:ℝ)^2) :
    w.map (sourceBandCost n) = w.map (highPrimeCost (Real.sqrt (Real.log n))) := by
  apply List.map_congr_left
  intro m h
  apply sourceBandCost_eq_high
  have hM : (1:ℝ)≤m := by exact_mod_cast (show 1≤m by have := hm m h; omega)
  have hZ : 0≤Real.log (m:ℝ) := Real.log_nonneg hM
  have hPos : (0:ℝ)<m := lt_of_lt_of_le (by norm_num) hM
  have hp (a : ℕ) (ha : a∈w) : 0<a := (show 0<2 by decide).trans_le (hm a ha)
  have hprod := source_nat_prod_pos w hp
  have hLe : (m:ℝ)≤w.prod := by exact_mod_cast Nat.le_of_dvd hprod (List.dvd_prod h)
  rw [← Real.exp_log hPos]
  have hLog := Real.log_le_log hPos hLe
  rw [← sourceFullWordLog_eq_prod w hp] at hLog
  exact Real.exp_le_exp.mpr (hLog.trans hW)

theorem source_literal_light_with_lower_is_multi (n : ℕ) (eta : ℝ) (w : List ℕ)
    (hn : 1<n) (hW : w.length=sourceLiteralLength n)
    (hm : ∀ m ∈ w,2≤m) (hLight : sourceLiteralLightWord n eta w)
    (hPrefix : 3*(n:ℝ)≤sourceFullWordLog (w.take (sourceLiteralPrefixLength n)))
    (hBurn : 8*Real.log n≤sourceFullWordLog
      ((w.drop (sourceLiteralPrefixLength n)).take (sourceLiteralBurnLength n))) :
    sourceMultiWordAdmissible n 1 eta w := by
  have hNC : (1:ℝ)<n := by exact_mod_cast hn
  have hlog0 : 0 ≤ Real.log (n:ℝ) := Real.log_nonneg hNC.le
  have hLog : (Real.log (n:ℝ))^2≤(n:ℝ)^2 := pow_le_pow_left₀ hlog0
    (by linarith [Real.log_le_sub_one_of_pos (by positivity : (0:ℝ)<n)]) 2
  obtain ⟨hp,hpB,hc,hcB⟩ := hLight
  rw [source_positive_word_band_eq n _ (fun m hm' => hm m (List.mem_of_mem_take hm')) hp] at hpB
  rw [source_positive_word_band_eq n _ (fun m hm' => hm m (List.mem_of_mem_drop hm')) (hc.trans hLog)] at hcB
  have hK : sourceMultiPrefixLength (n:ℝ) 1 0=sourceLiteralPrefixLength n := by
    unfold sourceMultiPrefixLength sourceLiteralPrefixLength
    norm_num
    exact_mod_cast (Nat.ceil_natCast (R:=ℝ) (4*n))
  have hC : ⌈(1:ℝ)⌉₊=1 := by norm_num
  unfold sourceMultiWordAdmissible
  simp only [hC,Nat.sub_self,hK,div_one]
  refine ⟨hW,?_,?_,?_,hBurn⟩
  · have hp' : sourceMultiPrefixWord n (↑n) eta (w.take (sourceLiteralPrefixLength n)) :=
      ⟨hPrefix,hp,hpB⟩
    rw [show Finset.range 1={0} by decide]
    rw [Finset.filter_singleton,if_pos]
    · decide
    · simpa [hK] using hp'
  · exact hc
  · exact hcB

#print axioms source_literal_light_with_lower_is_multi

end
end QuantitativePratt
