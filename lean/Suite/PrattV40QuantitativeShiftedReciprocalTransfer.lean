import Suite.PrattV40QuantitativeShiftedRankinCountTransfer

namespace QuantitativePratt
open Classical
open scoped BigOperators ENNReal
noncomputable section

theorem source_readPrimePath_mul_prod_le (q : ℕ) (w : List ℕ) :
    q*w.prod≤Pratt.readPrimePath q w := by
  rw [←Pratt.primePathForm_leading_product,Pratt.primePathForm_read,mul_comm q]
  exact Nat.le_add_right _ _

theorem source_log_product_of_route_le (q : ℕ) (hq : 0<q) (w : List ℕ)
    (hW : ∀ m∈w,0<m) (Y : ℝ) (hY : (Pratt.readPrimePath q w:ℝ)≤Y) :
    sourceFullWordLog w≤Real.log Y := by
  have H := source_readPrimePath_mul_prod_le q w
  have h0 : (w.prod:ℝ)>0 := by exact_mod_cast source_nat_prod_pos w hW
  have h1 : (w.prod:ℝ)≤Y := by
    calc
      _ ≤ ((q*w.prod:ℕ):ℝ) := by exact_mod_cast Nat.le_mul_of_pos_left _ hq
      _ ≤ (Pratt.readPrimePath q w:ℝ) := by exact_mod_cast H
      _ ≤ _ := hY
  rw [sourceFullWordLog_eq_prod w hW]
  exact Real.log_le_log h0 h1

theorem sourceFullWordLog_reverse (w : List ℕ) : sourceFullWordLog w.reverse=sourceFullWordLog w := by
  simp [sourceFullWordLog,List.map_reverse,List.sum_reverse]

theorem source_shift_chain_reciprocal_from_row
    (P S : Finset ℕ) (hP : ∀ p∈P,p.Prime)
    [∀ p : ↥P,Fact p.val.Prime] (q n : ℕ) (hq : 0<q)
    (e Y a U : ℝ) (he : 0≤e) (hY : 1≤Y) (hU : 0≤U)
    (Z : Finset (List ℕ))
    (hZ : ∀ w∈Z,w.length=n ∧ (∀ m∈w,m∈S) ∧ (∀ m∈w,0<m) ∧
      (∀ i≤w.length,∀ p∈P,¬p∣Pratt.readPrimePath q (w.take i)) ∧
      (Pratt.readPrimePath q w:ℝ)≤Y ∧ sourceFullWordLog w.reverse≤a)
    (hRow : ∀ b : Pratt.PrattFKLState P,
      (∑ t : ShiftHistory P S hP n b,
        if sourceFullWordLog (shiftHistoryWord hP n b t)≤a
        then shiftWordWeight (1+e) (shiftHistoryWord hP n b t) else 0)≤ENNReal.ofReal U) :
    (∑ w∈Z,1/(Pratt.readPrimePath q w:ℝ)) ≤
      (1/(q:ℝ))*Y^e*(Fintype.card (Pratt.PrattFKLState P):ℝ)*U := by
  have HU := source_shift_column_transfer P S hP q n (1+e) (fun w=>sourceFullWordLog w≤a) Z
    (fun w hw=>⟨(hZ w hw).1,(hZ w hw).2.1,(hZ w hw).2.2.2.1,(hZ w hw).2.2.2.2.2⟩)
    (ENNReal.ofReal U) hRow
  simp_rw [source_shiftWordWeight_eq_prod] at HU
  rw [←ENNReal.ofReal_sum_of_nonneg (fun w _=>by positivity),←ENNReal.ofReal_natCast,
    ←ENNReal.ofReal_mul (Nat.cast_nonneg _)] at HU
  have H' := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp HU
  have hsingle (w : List ℕ) (hw : w∈Z) :
      1/(Pratt.readPrimePath q w:ℝ)≤(1/(q:ℝ))*Y^e*(w.prod:ℝ)^(-(1+e)) := by
    have hP0 : (0:ℝ)<w.prod := by exact_mod_cast source_nat_prod_pos w ((hZ w hw).2.2.1)
    have hQ0 : (0:ℝ)<q := by exact_mod_cast hq
    have H₀ : (q:ℝ)*(w.prod:ℝ)≤Pratt.readPrimePath q w := by exact_mod_cast source_readPrimePath_mul_prod_le q w
    have hPY : (w.prod:ℝ)≤Y := by
      have H : w.prod ≤ q*w.prod := Nat.le_mul_of_pos_left _ hq
      have H' : (w.prod:ℝ)≤(q:ℝ)*(w.prod:ℝ) := by exact_mod_cast H
      exact (H'.trans H₀).trans ((hZ w hw).2.2.2.2.1)
    have hPow := Real.rpow_le_rpow hP0.le hPY he
    have hFold : (w.prod:ℝ)^e*(w.prod:ℝ)^(-(1+e))=1/(w.prod:ℝ) := by
      rw [←Real.rpow_add hP0,show e+-(1+e)=(-1:ℝ) by ring,Real.rpow_neg_one,one_div]
    refine (one_div_le_one_div_of_le (by positivity) H₀).trans ?_
    rw [←one_div_mul_one_div,←hFold,←mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hPow (by positivity)) (by positivity)
  calc
    _ ≤ ∑ w∈Z,(1/(q:ℝ))*Y^e*(w.prod:ℝ)^(-(1+e)) := Finset.sum_le_sum hsingle
    _ ≤ _ := by
      rw [←Finset.mul_sum, mul_assoc ((1/(q:ℝ))*Y^e)]
      exact mul_le_mul_of_nonneg_left H' (by positivity)

#print axioms source_shift_chain_reciprocal_from_row
end
end QuantitativePratt
