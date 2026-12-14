import Suite.PrattV40QuantitativeShiftedRankinCountTransfer
import Suite.PrattV40QuantitativeHistoryTrace

namespace QuantitativePratt
open Classical
open scoped BigOperators ENNReal
noncomputable section

theorem source_wordMultiplier_eq_list_prod (l : List ℕ) : Pratt.wordMultiplier l=l.prod := by
  induction l with
  | nil => rfl
  | cons m l ih => simp [Pratt.wordMultiplier_cons,ih]

theorem source_pos_shiftWeight_factor (e : ℝ) (l : List ℕ)
    (hL : ∀ m∈l,0<m) :
    shiftWordWeight (1+e) l=
      ENNReal.ofReal (Real.exp (-e*sourceFullWordLog l))*ENNReal.ofReal (1/(l.prod:ℝ)) := by
  have hP : (0:ℝ)<l.prod := by exact_mod_cast source_nat_prod_pos l hL
  rw [source_shiftWordWeight_eq_prod,sourceFullWordLog_eq_prod l hL,←ENNReal.ofReal_mul (Real.exp_nonneg _)]
  have HH : Real.exp (-e*Real.log (l.prod:ℝ))=(l.prod:ℝ)^(-e) := by
    rw [Real.rpow_def_of_pos hP,mul_comm]
  rw [HH,one_div,←Real.rpow_neg_one,←Real.rpow_add hP]
  congr 2
  ring

theorem source_smooth_shiftWeight_factor (P : Finset ℕ) (hP : ∀ p∈P,p.Prime)
    (hP₂ : 2∈P) (e : ℝ) (n : ℕ) (b : Pratt.PrattFKLState P)
    (v : SmoothHistory P hP n b) :
    shiftWordWeight (1+e) (smoothHistoryWord hP n b v)=
      ENNReal.ofReal (Real.exp (-e*sourceFullWordLog (smoothHistoryWord hP n b v)))*
        smoothHistoryWeight hP n b v := by
  have hPos : ∀ n b (v : SmoothHistory P hP n b),∀ m∈smoothHistoryWord hP n b v,0<m := by
    intro n
    induction n with
    | zero => simp [smoothHistoryWord]
    | succ n ih =>
      intro b v m hm
      obtain he|he:=List.mem_cons.mp hm
      · exact he ▸ ((by decide : 0<2).trans_le (smoothChoice_multiplier_ge_two hP₂ v.1))
      · exact ih _ _ _ he
  rw [source_pos_shiftWeight_factor e _ (hPos n b v),smoothHistoryWeight_eq_reciprocal,
    source_wordMultiplier_eq_list_prod]

#print axioms source_smooth_shiftWeight_factor
end
end QuantitativePratt
