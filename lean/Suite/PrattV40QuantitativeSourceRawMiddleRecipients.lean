import Suite.PrattV40QuantitativeMiddleTerminalFixedMassWeighted
import Suite.PrattV40QuantitativeSourceMiddleLastLabels

namespace QuantitativePratt
open Classical
open scoped BigOperators ENNReal
noncomputable section

def sourceRawMiddleRecipients (Q : Finset ℕ) (Y : ℕ) : Finset ℕ :=
  (Finset.range (Nat.log 2 Y+1)).biUnion (fun h =>
    Q.biUnion (fun q=>(sourceMiddleWords Y h q).image (Pratt.readPrimePath q)))

theorem source_raw_middle_recipient_mem (Q : Finset ℕ) (Y q : ℕ) (hq : q.Prime)
    (hqQ : q∈Q) (w : List ℕ) (hW : ∀ m∈w,2≤m)
    (hPr : ∀ i≤w.length,(Pratt.readPrimePath q (w.take i)).Prime)
    (hY : Pratt.readPrimePath q w≤Y) :
    Pratt.readPrimePath q w∈sourceRawMiddleRecipients Q Y := by
  have hP : 2^w.length≤Y :=
    ((Nat.le_mul_of_pos_right _ hq.pos).trans (Pratt.primePath_doubling w q hW)).trans hY
  have hLen : w.length≤Nat.log 2 Y := by
    by_contra! h
    have ht := Nat.lt_pow_succ_log_self (b:=2) (by decide) Y
    have hPow : (2:ℕ)^(Nat.log 2 Y+1)≤2^w.length :=
      pow_le_pow_right₀ (by decide) (Nat.succ_le_of_lt h)
    exact (not_lt_of_ge (hPow.trans hP)) ht
  have hF := Pratt.pratt_finite_prime_words_mem Y q w hq.pos hW hPr hY
  apply Finset.mem_biUnion.mpr
  refine ⟨w.length,Finset.mem_range.mpr (by omega),Finset.mem_biUnion.mpr ⟨q,hqQ,?_⟩⟩
  refine Finset.mem_image.mpr ⟨w,Finset.mem_filter.mpr ⟨hF,rfl,?_,hPr,hY⟩,rfl⟩
  intro m hmem
  exact Finset.mem_Icc.mpr ⟨hW m hmem,(Pratt.pratt_word_multiplier_le_endpoint q w hq.pos hW m hmem).trans hY⟩

theorem source_raw_middle_recipient_mass (T Y : ℕ) (hT : 2≤T) (hY : 1≤Y)
    (Q : Finset ℕ) (hQ : ∀ q∈Q,T<q ∧ q≤Y) (e : ℝ) (he : 0<e) (he1 : e≤1) :
    let C := (56/5:ℝ)*Real.exp (-e*Real.log T)/(Real.log T*e)
    (∑ p∈sourceRawMiddleRecipients Q Y,1/(p:ℝ))≤
      ((Nat.log 2 Y+1:ℕ):ℝ)*(Y:ℝ)^e*Real.exp (5*(T:ℝ))*
      Real.exp (C*(Nat.log 2 Y:ℝ))*(∑ q∈Q,1/(q:ℝ)) := by
  intro C
  let P := sourceCutoffPrimeSet T
  let S := Finset.Icc 2 Y
  have hP (p : ℕ) (hp : p∈P) := ((sourceCutoffPrimeSet_exact T p).mp hp).1
  letI (p : P) : Fact p.val.Prime := ⟨hP p.val p.prop⟩
  have hR : 0<Real.log T := Real.log_pos (by exact_mod_cast (show 1<T by omega))
  have hC0 : 0≤C := by dsimp [C]; positivity
  let U := Real.exp (C*(Nat.log 2 Y:ℝ))
  let B := (Y:ℝ)^e*Real.exp (5*(T:ℝ))*U*(∑ q∈Q,1/(q:ℝ))
  let I := Finset.range (Nat.log 2 Y+1)
  have hExact (p : ℕ) : p∈P↔p.Prime ∧ p≤T := by simpa [P,sourceCutoffPrimeSet,Finset.mem_range,Nat.lt_succ_iff,and_comm]
  have hRow (n : ℕ) (hn : n∈I) (b : Pratt.PrattFKLState P) :
    (∑ t : ShiftHistory P S hP n b,
      if sourceFullWordLog (shiftHistoryWord hP n b t)≤Real.log Y
      then shiftWordWeight (1+e) (shiftHistoryWord hP n b t) else 0)≤ENNReal.ofReal U := by
    have H := (source_shifted_history_row_mass P S T hT hExact hP
      (fun m hm=>(Finset.mem_Icc.mp hm).1) e he he1 n b).1
    refine (Finset.sum_le_sum (fun t _ => by split <;> simp)).trans (H.trans ?_)
    change (ENNReal.ofReal (Real.exp C))^n≤_
    rw [←ENNReal.ofReal_pow (Real.exp_nonneg _),←Real.exp_nat_mul]
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.mpr
    have hN : (n:ℝ)≤Nat.log 2 Y := by exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
    nlinarith [mul_le_mul_of_nonneg_left hN hC0]
  have hOne (n : ℕ) (hn : n∈I) :
    (∑ p∈Q.biUnion (fun q=>(sourceMiddleWords Y n q).image (Pratt.readPrimePath q)),1/(p:ℝ))≤B := by
    have H := source_middle_terminal_reciprocal_fixed_length_weighted T Y n hY P S Q hP
      (sourceCutoffPrimeSet_exact T) (sourceMiddleWords Y n) hQ (Real.log Y) e U he.le
      (Real.exp_nonneg _) (fun q hq w hw=>by
        obtain ⟨hn,hM,hPr,hY⟩:=(Finset.mem_filter.mp hw).2
        exact ⟨hn, fun m hm=>⟨hM m hm,(Finset.mem_Icc.mp (hM m hm)).1⟩,hPr,hY⟩) le_rfl (hRow n hn)
    refine H.trans ?_
    have K := source_cutoff_actual_state_count T hT P hP (sourceCutoffPrimeSet_exact T)
    have HH := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left K (show 0≤(∑ q∈Q,1/(q:ℝ))*(Y:ℝ)^e by positivity))
      (show 0≤U by exact Real.exp_nonneg _)
    exact HH.trans_eq (by dsimp [B]; ring)
  calc
    _ ≤ ∑ h∈I,∑ p∈Q.biUnion (fun q=>(sourceMiddleWords Y h q).image (Pratt.readPrimePath q)),1/(p:ℝ) :=
      Pratt.pratt_biUnion_nonneg_sum _ _ _ (fun _=>by positivity)
    _ ≤ ∑ _∈I,B := Finset.sum_le_sum hOne
    _ = _ := by dsimp [I,B,U]; simp [Finset.sum_const,nsmul_eq_mul]; ring

#print axioms source_raw_middle_recipient_mem
#print axioms source_raw_middle_recipient_mass
end
end QuantitativePratt
