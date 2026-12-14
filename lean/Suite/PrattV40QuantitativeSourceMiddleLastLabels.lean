import Suite.PrattV40QuantitativeMiddleTerminalFixedMass
import Suite.PrattV40QuantitativeCutoffStateCount
import Suite.PrattV40QuantitativeFixedLongAboveCutoff

namespace QuantitativePratt
open Classical Filter
open scoped BigOperators ENNReal
noncomputable section

def sourceMiddleBottom (T Y : ℕ) : Finset ℕ := (Finset.Ioc T Y).filter Nat.Prime

def sourceMiddleWords (Y h q : ℕ) : Finset (List ℕ) :=
  (Pratt.prattFinitePrimeWords Y q).filter (fun w =>
    w.length=h ∧ (∀ m∈w,m∈Finset.Icc 2 Y) ∧
      (∀ i≤w.length,(Pratt.readPrimePath q (w.take i)).Prime) ∧ Pratt.readPrimePath q w≤Y)

def sourceMiddleLastLabels (T Y h₀ : ℕ) : Finset ℕ :=
  (Finset.Icc h₀ (Nat.log 2 Y)).biUnion (fun h=>
    (sourceMiddleBottom T Y).biUnion (fun q=>
      (sourceMiddleWords Y h q).image (Pratt.readPrimePath q)))

theorem source_middle_last_labels_mem (T Y h₀ q : ℕ) (w : List ℕ)
    (hq : q.Prime) (hqT : T<q) (hqY : q≤Y) (hL : h₀≤w.length)
    (hm : ∀ m∈w,2≤m)
    (hp : ∀ i≤w.length,(Pratt.readPrimePath q (w.take i)).Prime)
    (hY : Pratt.readPrimePath q w≤Y) :
    Pratt.readPrimePath q w ∈ sourceMiddleLastLabels T Y h₀ := by
  have hP : 2^w.length≤Y :=
    ((Nat.le_mul_of_pos_right _ hq.pos).trans (Pratt.primePath_doubling w q hm)).trans hY
  have hLen : w.length≤Nat.log 2 Y := by
    by_contra! h
    have ht := Nat.lt_pow_succ_log_self (b:=2) (by decide) Y
    have hPow : (2:ℕ)^(Nat.log 2 Y+1)≤2^w.length :=
      pow_le_pow_right₀ (by decide) (Nat.succ_le_of_lt h)
    exact (not_lt_of_ge (hPow.trans hP)) ht
  have hF := Pratt.pratt_finite_prime_words_mem Y q w hq.pos hm hp hY
  apply Finset.mem_biUnion.mpr
  refine ⟨w.length,Finset.mem_Icc.mpr ⟨hL,hLen⟩,?_⟩
  apply Finset.mem_biUnion.mpr
  refine ⟨q,Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hqT,hqY⟩,hq⟩,?_⟩
  refine Finset.mem_image.mpr ⟨w,Finset.mem_filter.mpr ⟨hF,rfl,?_,hp,hY⟩,rfl⟩
  intro m hmem
  exact Finset.mem_Icc.mpr ⟨hm m hmem,(Pratt.pratt_word_multiplier_le_endpoint q w hq.pos hm m hmem).trans hY⟩

theorem source_middle_last_labels_bound :
    ∃ c₃ γ : ℝ, 0<c₃ ∧ 0<γ ∧ ∀ᶠ T : ℕ in atTop,
      ∀ Y h₀ : ℕ,1≤Y→T≤h₀→
      Real.log Y≤c₃*Real.exp (γ*(sourceLogStar T:ℝ))*h₀ →
      let R := Real.log T
      let e := 4*Real.log R/R
      (∑ r∈sourceMiddleLastLabels T Y h₀,1/(r:ℝ))≤
        ((Nat.log 2 Y+1:ℕ):ℝ)*(1+Real.log Y)*(Y:ℝ)^e*Real.exp (5*(T:ℝ))*
          Real.exp (-((h₀:ℝ)/(44*R^(1/4:ℝ)))) := by
  obtain ⟨c₃,γ,hc,hγ,H⟩ := source_unrestricted_mass_actual
  refine ⟨c₃,γ,hc,hγ,?_⟩
  have hTlarge := (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually
    (eventually_ge_atTop (1:ℝ))
  filter_upwards [H,hTlarge,eventually_ge_atTop (2:ℕ)] with T H hR hT
  simp only [Function.comp_apply] at hR
  intro Y h₀ hY hh₀ hBudget R e
  let P := sourceCutoffPrimeSet T
  let S := Finset.Icc 2 Y
  let Q := sourceMiddleBottom T Y
  let W := sourceMiddleWords Y
  let I := Finset.Icc h₀ (Nat.log 2 Y)
  let U := Real.exp (-((h₀:ℝ)/(44*R^(1/4:ℝ))))
  let F := (1+Real.log Y)*(Y:ℝ)^e*Real.exp (5*(T:ℝ))*U
  have hP (p : ℕ) (hp : p∈P) := ((sourceCutoffPrimeSet_exact T p).mp hp).1
  letI (p : P) : Fact p.val.Prime := ⟨hP p.val p.prop⟩
  have hR0 : 0<R := by dsimp [R]; linarith
  have hRLog : 0≤Real.log R := Real.log_nonneg hR
  have he : 0≤e := by dsimp [e]; positivity
  have hLogY : 0≤Real.log (Y:ℝ) := Real.log_nonneg (by exact_mod_cast hY)
  have hF : 0≤F := by dsimp [F]; positivity
  have hUpos : 0≤U := Real.exp_nonneg _
  have hRow (h : ℕ) (hh : h∈I) (b : Pratt.PrattFKLState P) :
      (∑ t : ShiftHistory P S hP h b,
        if sourceFullWordLog (shiftHistoryWord hP h b t)≤Real.log Y
        then shiftWordWeight (1+e) (shiftHistoryWord hP h b t) else 0)≤ENNReal.ofReal U := by
    have hh₀' := (Finset.mem_Icc.mp hh).1
    have H' := H P S hP (sourceCutoffPrimeSet_exact T) (fun m hm=>(Finset.mem_Icc.mp hm).1)
      h (hh₀.trans hh₀') b
    have hB : Real.log Y≤c₃*Real.exp (γ*(sourceLogStar T:ℝ))*h := hBudget.trans
      (mul_le_mul_of_nonneg_left (by exact_mod_cast hh₀') (by positivity))
    refine (Finset.sum_le_sum (fun t _=>?_)).trans (H'.trans ?_)
    · split_ifs with ht ht'
      · exact le_rfl
      · exact (ht' (ht.trans hB)).elim
      · exact zero_le _
      · exact le_rfl
    · apply ENNReal.ofReal_le_ofReal
      apply Real.exp_le_exp.mpr
      have HD : (h₀:ℝ)/(44*R^(1/4:ℝ))≤(h:ℝ)/(44*R^(1/4:ℝ)) :=
        div_le_div_of_nonneg_right (by exact_mod_cast hh₀') (by positivity)
      exact neg_le_neg HD
  have hOne (h : ℕ) (hh : h∈I) :
      (∑ r∈Q.biUnion (fun q=>(W h q).image (Pratt.readPrimePath q)),1/(r:ℝ))≤F := by
    have B := source_middle_terminal_reciprocal_fixed_length T Y h hY P S Q hP (sourceCutoffPrimeSet_exact T)
      (W h) (fun q hq=>Finset.mem_Ioc.mp (Finset.mem_filter.mp hq).1)
      (Real.log Y) e U he hUpos (fun q hq w hw=>by
        obtain ⟨hn,hM,hPrime,hEnd⟩:=(Finset.mem_filter.mp hw).2
        exact ⟨hn,fun m hm=>⟨hM m hm,(Finset.mem_Icc.mp (hM m hm)).1⟩,hPrime,hEnd⟩)
      le_rfl (hRow h hh)
    exact B.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (source_cutoff_actual_state_count T hT P hP (sourceCutoffPrimeSet_exact T))
      (by positivity)) hUpos)
  change (∑ r∈I.biUnion (fun h=>Q.biUnion (fun q=>(W h q).image (Pratt.readPrimePath q))),1/(r:ℝ))≤_
  calc
    _ ≤ ∑ h∈I,∑ r∈Q.biUnion (fun q=>(W h q).image (Pratt.readPrimePath q)),1/(r:ℝ) :=
      Pratt.pratt_biUnion_nonneg_sum _ _ _ (fun _=>by positivity)
    _ ≤ ∑ _∈I,F := Finset.sum_le_sum hOne
    _ = (I.card:ℝ)*F := by simp [Finset.sum_const,nsmul_eq_mul]
    _ ≤ _ := by
      have hI : I⊆Finset.range (Nat.log 2 Y+1) := fun h hh=>
        Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hh).2)
      have H := Finset.card_le_card hI
      rw [Finset.card_range] at H
      exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr H) hF).trans_eq (by dsimp [F,U]; ring)

#print axioms source_middle_last_labels_mem
#print axioms source_middle_last_labels_bound
end
end QuantitativePratt
