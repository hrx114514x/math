import Suite.PrattV40QuantitativeActualUnrestrictedMass
import Suite.PrattV40QuantitativeShiftedReciprocalTransfer
import Suite.PrattResumeFinitePrimeWords

namespace QuantitativePratt
open Classical
open scoped BigOperators ENNReal
noncomputable section

/-- The positive-prime route grows from every prefix by appending
multipliers at least two, so it remains above the original starting prime. -/
theorem source_route_label_above_start (q : ℕ) (w : List ℕ) (hw : ∀ m∈w,2≤m) :
    ∀ i≤w.length,q≤Pratt.readPrimePath q (w.take i) := by
  intro i hi
  have hsub (m : ℕ) (hm : m∈w.take i) : 2≤m := hw m (List.mem_of_mem_take hm)
  have H := Pratt.primePath_doubling (w.take i) q hsub
  exact (Nat.le_mul_of_pos_left _ (by positivity)).trans H

theorem source_above_cutoff_length_count
    (T : ℕ) (P S : Finset ℕ) (hP : ∀ p∈P,p.Prime)
    [∀ p : ↥P,Fact p.val.Prime] (HP : sourceAllPrimesThrough P T)
    (q n : ℕ) (hq : T<q) (X c₃ γ : ℝ) (hX : 1≤X) (hγ : 0<γ)
    (hS : ∀ m∈S,2≤m)
    (hLog : Real.log X≤c₃*Real.exp (γ*(sourceLogStar T:ℝ))*n)
    (Z : Finset (List ℕ))
    (hZ : ∀ w∈Z,w.length=n ∧ (∀ m∈w,m∈S) ∧
      (∀ i≤w.length,(Pratt.readPrimePath q (w.take i)).Prime) ∧
      (Pratt.readPrimePath q w:ℝ)≤q*X)
    (hR : 1≤Real.log T)
    (hRow : ∀ b : Pratt.PrattFKLState P,
      (∑ t : ShiftHistory P S hP n b,
        if sourceFullWordLog (shiftHistoryWord hP n b t)≤ c₃*Real.exp (γ*(sourceLogStar T:ℝ))*n
        then shiftWordWeight (1+4*Real.log (Real.log T)/Real.log T) (shiftHistoryWord hP n b t)
        else 0)≤ ENNReal.ofReal (Real.exp (-((n:ℝ)/(44*(Real.log T)^(1/4:ℝ)))))) :
    (Z.card:ℝ)≤X^(1+4*Real.log (Real.log T)/Real.log T)*(Fintype.card (Pratt.PrattFKLState P):ℝ)*
      Real.exp (-((n:ℝ)/(44*(Real.log T)^(1/4:ℝ)))) := by
  have hR0 : 0<Real.log T := by linarith
  have hLL : 0≤Real.log (Real.log T) := Real.log_nonneg hR
  apply source_shift_rankin_count_from_row P S hP q n _ X
    (c₃*Real.exp (γ*(sourceLogStar T:ℝ))*n) (by positivity) hX Z ?_ _ (by positivity) hRow
  intro w hw
  obtain ⟨hL,hm,hprime,hY⟩ := hZ w hw
  have hm2 (m : ℕ) (hm' : m∈w) := hS m (hm m hm')
  have hm0 (m : ℕ) (hm' : m∈w) : 0<m := by linarith [hm2 m hm']
  have hwp := source_nat_prod_pos w hm0
  have hq0 : (0:ℝ)<q := by exact_mod_cast (show 0<q by omega)
  have hX' : (w.prod:ℝ)≤X := by
    apply le_of_mul_le_mul_left _ hq0
    have HH : (q:ℝ)*(w.prod:ℝ)≤Pratt.readPrimePath q w := by
      exact_mod_cast source_readPrimePath_mul_prod_le q w
    exact HH.trans hY
  refine ⟨hL,hm,?_,hwp,hX',?_⟩
  · intro i hi p hp hdiv
    have hQ := hprime i hi
    have hLt := hq.trans_le (source_route_label_above_start q w hm2 i hi)
    obtain ⟨hpr,hpT⟩ := (HP p).mp hp
    have he := Nat.prime_eq_prime_of_dvd_pow hpr hQ (by simpa using hdiv : p∣(Pratt.readPrimePath q (w.take i))^1)
    have hpT' : p≤T := by exact_mod_cast hpT
    omega
  · rw [sourceFullWordLog_reverse,sourceFullWordLog_eq_prod w hm0]
    exact (Real.log_le_log (by exact_mod_cast hwp) hX').trans hLog

#print axioms source_above_cutoff_length_count
end
end QuantitativePratt
