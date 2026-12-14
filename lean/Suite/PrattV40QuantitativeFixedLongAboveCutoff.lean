import Suite.PrattV40QuantitativeFixedLongLengthCount
import Suite.PrattV40QuantitativeFixedLongGeometricSeries
import Suite.PrattV40QuantitativeFixedLongParameters

namespace QuantitativePratt
open Filter Classical
open scoped BigOperators ENNReal
noncomputable section

def sourceCutoffPrimeSet (T : ℕ) : Finset ℕ := (Finset.range (T+1)).filter Nat.Prime

theorem sourceCutoffPrimeSet_exact (T : ℕ) : sourceAllPrimesThrough (sourceCutoffPrimeSet T) T := by
  intro p
  simp [sourceCutoffPrimeSet,Finset.mem_range,Nat.lt_succ_iff,and_comm]

/-- Exact above-cutoff part of §10, uniform in the bottom prime and
the selected finite family. The separate first crossing is not here. -/
theorem source_shift_above_cutoff_long_power (a : ℝ) (ha : 0<a) :
    ∃ (T : ℕ) (δ C : ℝ), 0<δ ∧ 0<C ∧
      ∀ᶠ X : ℝ in atTop, ∀ (q : ℕ),T<q→∀ Z : Finset (List ℕ),
        (∀ w∈Z,(∀ m∈w,2≤m) ∧ (∀ i≤w.length,(Pratt.readPrimePath q (w.take i)).Prime) ∧
          (Pratt.readPrimePath q w:ℝ)≤q*X ∧ (a/2)*Real.log X≤w.length) →
        (Z.card:ℝ)≤ C*X^(1-δ) := by
  obtain ⟨c₃,γ,hc,hγ,Hmass⟩:=source_unrestricted_mass_actual
  have Hpar := source_fixed_saving_parameters a c₃ γ ha hc hγ
  obtain ⟨T,HM,HP⟩ := (Hmass.and Hpar).exists
  let R := Real.log T
  let e := 4*Real.log R/R
  let c := 1/(44*R^(1/4:ℝ))
  let δ := c*a/4
  obtain ⟨hR,hGain,he⟩:=HP
  have hR0 : 0<R := by linarith
  have hc0 : 0<c := by dsimp [c]; positivity
  have hδ0 : 0<δ := by dsimp [δ]; positivity
  let P := sourceCutoffPrimeSet T
  have hP : ∀ p∈P,p.Prime := fun p hp=>((sourceCutoffPrimeSet_exact T p).mp hp).1
  letI (p : P) : Fact p.val.Prime := ⟨hP p.val p.prop⟩
  let C := (Fintype.card (Pratt.PrattFKLState P):ℝ)/(1-Real.exp (-c))
  have hDen : 0<1-Real.exp (-c) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  have hC : 0<C := div_pos (by exact_mod_cast (Fintype.card_pos_iff.mpr ⟨fun _=>1⟩)) hDen
  refine ⟨T,δ,C,hδ0,hC,?_⟩
  filter_upwards [eventually_ge_atTop (Real.exp (2*(T:ℝ)/a+1)),eventually_ge_atTop (1:ℝ)] with X hXbig hX
  intro q hq Z hZ
  let S := (Z.biUnion (fun w=>w.toFinset))
  have hS : ∀ m∈S,2≤m := by
    intro m hm
    obtain ⟨w,hw,hm⟩ := Finset.mem_biUnion.mp hm
    exact (hZ w hw).1 m (List.mem_toFinset.mp hm)
  let J := Nat.ceil ((a/2)*Real.log X)
  let N := Z.sup List.length + 1
  let Y (i : ℕ) := Z.filter (fun w=>w.length=i)
  have hX0 : 0<X := by linarith
  have hL0 : 0≤Real.log X := Real.log_nonneg hX
  have hJt : T≤J := by
    have hL := (Real.le_log_iff_exp_le hX0).mpr hXbig
    have H := mul_le_mul_of_nonneg_left hL (show 0≤a/2 by positivity)
    have H' := Nat.le_ceil ((a/2)*Real.log X)
    have hA : a/2*(2*(T:ℝ)/a+1)=(T:ℝ)+a/2 := by field_simp <;> ring
    rw [hA] at H
    exact_mod_cast (show (T:ℝ)≤J by dsimp [J]; linarith)
  have hMaps (w : List ℕ) (hw : w∈Z) : w.length∈Finset.Ico J N := by
    exact Finset.mem_Ico.mpr ⟨Nat.ceil_le.mpr (hZ w hw).2.2.2,
      Nat.lt_succ_of_le (Finset.le_sup (f:=List.length) hw)⟩
  have hCount (i : ℕ) (hi : i∈Finset.Ico J N) :
      ((Y i).card:ℝ)≤X^(1+e)*(Fintype.card (Pratt.PrattFKLState P):ℝ)*Real.exp (-c*i) := by
    have hiJ := (Finset.mem_Ico.mp hi).1
    have hiT := hJt.trans hiJ
    have hiLog : (a/2)*Real.log X ≤ (i:ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast hiJ)
    have hGain0 : 0≤c₃*Real.exp (γ*(sourceLogStar T:ℝ)) := by positivity
    have hBudget : Real.log X≤c₃*Real.exp (γ*(sourceLogStar T:ℝ))*i := by
      have H := mul_le_mul_of_nonneg_right hGain (show (0:ℝ) ≤ (i:ℝ) by positivity)
      have H' := mul_le_mul_of_nonneg_left hiLog (show 0≤2/a by positivity)
      have he : 2/a*(a/2*Real.log X)=Real.log X := by field_simp <;> ring
      exact (he ▸ H').trans H
    have HR := HM P S hP (sourceCutoffPrimeSet_exact T) hS i hiT
    have H := source_above_cutoff_length_count T P S hP (sourceCutoffPrimeSet_exact T) q i hq X c₃ γ hX hγ hS hBudget
      (Y i) (fun w hw=>by
        obtain ⟨hw₀,hw₁⟩:=Finset.mem_filter.mp hw
        refine ⟨hw₁,?_,(hZ w hw₀).2.1,(hZ w hw₀).2.2.1⟩
        intro m hm
        exact Finset.mem_biUnion.mpr ⟨w,hw₀,List.mem_toFinset.mpr hm⟩) hR HR
    convert H using 2 <;> dsimp [c,e,R] <;> ring
  have Hsum : (Z.card:ℝ) = ∑ i∈Finset.Ico J N,((Y i).card:ℝ) := by
    calc
      _ = ∑ _ ∈ Z,(1:ℝ) := by simp
      _ = ∑ i∈Finset.Ico J N,∑ _∈Y i,(1:ℝ) := (Finset.sum_fiberwise_of_maps_to hMaps (fun _=>(1:ℝ))).symm
      _ = _ := by simp
  rw [Hsum]
  calc
    _ ≤ ∑ i∈Finset.Ico J N,X^(1+e)*(Fintype.card (Pratt.PrattFKLState P):ℝ)*Real.exp (-c*i) :=
      Finset.sum_le_sum hCount
    _ ≤ X^(1+e)*(Fintype.card (Pratt.PrattFKLState P):ℝ)*(Real.exp (-c*J)/(1-Real.exp (-c))) := by
      rw [←Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (source_finite_exp_tail c hc0 N J) (by positivity)
    _ ≤ C*X^(1-δ) := by
      have hF : Real.exp (-c*(J:ℝ)) ≤ Real.exp (-c*(a/2)*Real.log X) := by
        apply Real.exp_le_exp.mpr
        have h := mul_le_mul_of_nonneg_left (Nat.le_ceil ((a/2)*Real.log X)) hc0.le
        linarith
      have hMul : X^(1+e)*Real.exp (-c*(a/2)*Real.log X)≤X^(1-δ) := by
        rw [mul_comm (-c*(a/2)),←Real.rpow_def_of_pos hX0,←Real.rpow_add hX0]
        exact Real.rpow_le_rpow_of_exponent_le hX (by
          have ht : a/(176*R^(1/4:ℝ))=δ := by dsimp [δ,c]; ring
          rw [ht] at he
          change e≤δ at he
          dsimp [δ] at he ⊢
          linarith)
      have hProd := mul_le_mul_of_nonneg_left hF (Real.rpow_nonneg hX0.le (1+e))
      convert mul_le_mul_of_nonneg_left (hProd.trans hMul) hC.le using 1 <;> dsimp [C] <;> ring

#print axioms source_shift_above_cutoff_long_power
end
end QuantitativePratt
