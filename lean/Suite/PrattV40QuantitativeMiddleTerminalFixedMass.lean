import Suite.PrattV40QuantitativeFixedLongLengthCount
import Suite.PrattResumeHarmonicBudget
import Suite.PrattResumeLastException

namespace QuantitativePratt
open Classical
open scoped BigOperators ENNReal
noncomputable section

theorem source_middle_terminal_reciprocal_fixed_length
    (T Y h : ℕ) (hY : 1≤Y)
    (P S Q : Finset ℕ) (hP : ∀ p∈P,p.Prime)
    [∀ p : ↥P, Fact p.val.Prime]
    (HP : sourceAllPrimesThrough P T)
    (W : ℕ→Finset (List ℕ)) (hQ : ∀ q∈Q,T<q ∧ q≤Y)
    (a e U : ℝ) (he : 0≤e) (hU : 0≤U)
    (hW : ∀ q∈Q,∀ w∈W q,w.length=h ∧ (∀ m∈w,m∈S ∧ 2≤m) ∧
      (∀ i≤w.length,(Pratt.readPrimePath q (w.take i)).Prime) ∧
      Pratt.readPrimePath q w≤Y)
    (hBudget : Real.log Y≤a)
    (hRow : ∀ b : Pratt.PrattFKLState P,
      (∑ t : ShiftHistory P S hP h b,
        if sourceFullWordLog (shiftHistoryWord hP h b t)≤a
        then shiftWordWeight (1+e) (shiftHistoryWord hP h b t) else 0)≤ENNReal.ofReal U) :
    (∑ r∈Q.biUnion (fun q=>(W q).image (Pratt.readPrimePath q)),1/(r:ℝ)) ≤
      (1+Real.log Y)*(Y:ℝ)^e*(Fintype.card (Pratt.PrattFKLState P):ℝ)*U := by
  let M := (Y:ℝ)^e*(Fintype.card (Pratt.PrattFKLState P):ℝ)*U
  have hQ0 (q : ℕ) (hq : q∈Q) : 0<q := by have H := hQ q hq; omega
  have hRoute (q : ℕ) (hq : q∈Q) :
      (∑ w∈W q,1/(Pratt.readPrimePath q w:ℝ))≤M*(1/(q:ℝ)) := by
    have H := source_shift_chain_reciprocal_from_row P S hP q h (hQ0 q hq) e Y a U he
      (by exact_mod_cast hY) hU (W q) ?_ hRow
    · dsimp [M]
      exact H.trans_eq (by ring)
    · intro w hw
      obtain ⟨hL,hM,hPrime,hEnd⟩:=hW q hq w hw
      have hw₂ (m : ℕ) (hm : m∈w) : 2≤m := (hM m hm).2
      have hw₀ (m : ℕ) (hm : m∈w) : 0<m := by linarith [hw₂ m hm]
      have hEnd' : (Pratt.readPrimePath q w:ℝ)≤Y := by exact_mod_cast hEnd
      refine ⟨hL,(fun m hm=>(hM m hm).1),hw₀,?_,hEnd',?_⟩
      · intro i hi p hp hd
        have hLt := (hQ q hq).1.trans_le (source_route_label_above_start q w hw₂ i hi)
        obtain ⟨hPr,hpT⟩ := (HP p).mp hp
        have he := Nat.prime_eq_prime_of_dvd_pow hPr (hPrime i hi)
          (by simpa using hd : p∣(Pratt.readPrimePath q (w.take i))^1)
        have hpT' : p≤T := by exact_mod_cast hpT
        omega
      · rw [sourceFullWordLog_reverse]
        exact (source_log_product_of_route_le q (hQ0 q hq) w hw₀ Y hEnd').trans hBudget
  have hHarm : (∑ q∈Q,1/(q:ℝ))≤1+Real.log Y := by
    refine (Finset.sum_le_sum_of_subset_of_nonneg (t:=Finset.Icc 1 Y) ?_ (fun _ _ _=>by positivity)).trans ?_
    · intro q hq
      exact Finset.mem_Icc.mpr ⟨hQ0 q hq,(hQ q hq).2⟩
    · exact Pratt.pratt_harmonic_upper Y hY
  calc
    _ ≤ ∑ q∈Q,∑ r∈(W q).image (Pratt.readPrimePath q),1/(r:ℝ) :=
      Pratt.pratt_biUnion_nonneg_sum _ _ _ (fun _=>by positivity)
    _ ≤ ∑ q∈Q,∑ w∈W q,1/(Pratt.readPrimePath q w:ℝ) :=
      Finset.sum_le_sum (fun q _=>Finset.sum_image_le_of_nonneg (fun _ _=>by positivity))
    _ ≤ ∑ q∈Q,M*(1/(q:ℝ)) := Finset.sum_le_sum hRoute
    _ ≤ _ := by
      rw [←Finset.mul_sum]
      exact (mul_le_mul_of_nonneg_left hHarm (by dsimp [M]; positivity)).trans_eq (by dsimp [M]; ring)

#print axioms source_middle_terminal_reciprocal_fixed_length
end
end QuantitativePratt
