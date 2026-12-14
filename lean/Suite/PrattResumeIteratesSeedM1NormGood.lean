import Suite.PrattResumeIteratesSeedNormalizeBounds
import Suite.PrattResumeIteratesSeedM1GoodRowExactCut
import Suite.PrattResumeIteratesSeedCellRange
import Suite.PrattResumeIteratesSeedSuccessorEnvelopes

namespace Pratt
open Filter Classical
open scoped Topology
noncomputable section
set_option maxHeartbeats 6500000

def prattSeedM1Row (P : ℕ) (θ : ℝ) (j q : ℕ) : ℝ :=
    if (q:ℝ)≤(P:ℝ)^(θ^j) then prattSeedCompanionG j ((P:ℝ)^(θ^j)) (q:ℝ)/(q:ℝ) else 0

theorem pratt_seed_m1_row_bounds (P : ℕ) (θ b : ℝ) (j q : ℕ)
    (hP : 1<P) (hb : 0<b) (hθ : 0≤θ) (hθ1 : θ≤1)
    (hq : (P:ℝ)^b≤(q:ℝ)) (B : ℝ) (hB : 0≤B) (hBG : prattSeedSpreadG j 1 b≤B) :
    0≤prattSeedM1Row P θ j q ∧ prattSeedM1Row P θ j q≤B/(q:ℝ) := by
  have hP1 : (1:ℝ)<P := by exact_mod_cast hP
  have hZP : (P:ℝ)^(θ^j)≤P := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hP1.le
      (pow_le_one₀ hθ hθ1 : θ^j≤1)
  unfold prattSeedM1Row
  split_ifs with h
  · have H := pratt_seed_companion_G_global_band (P:ℝ) b _ _ j hP1 hb hq h hZP
    exact ⟨div_nonneg H.1 (by positivity),div_le_div_of_nonneg_right (H.2.trans hBG) (by positivity)⟩
  · exact ⟨le_rfl,div_nonneg hB (by positivity)⟩

theorem pratt_seed_m1_cut_zero (P : ℕ) (θ : ℝ) (j q : ℕ) (hP : 1<P) (hθ : 0<θ)
    (hq : ¬(q:ℝ)≤(P:ℝ)^(θ^(j+1))) :
    prattFixedSpreadLift P θ (prattSeedM1Row P θ j) q=0 ∧ prattSeedM1Row P θ (j+1) q=0 := by
  refine ⟨?_,by simp only [prattSeedM1Row,if_neg hq]⟩
  unfold prattFixedSpreadLift
  apply Finset.sum_eq_zero
  intro t ht
  split_ifs with h
  · unfold prattSeedM1Row
    have hCut : ¬(t:ℝ)≤(P:ℝ)^(θ^j) := by
      intro hT
      have H := Real.rpow_le_rpow (show (0:ℝ)≤t by positivity) hT hθ.le
      rw [←Real.rpow_mul (by positivity : 0≤(P:ℝ)),←pow_succ] at H
      exact hq (h.2.trans H)
    rw [if_neg hCut]
  · rfl

theorem pratt_seed_m1_normal_good (P q j : ℕ) (θ η R C b B : ℝ)
    (hqP : q.Prime) (hP : 1<P) (hθ : 0<θ) (hθ1 : θ≤1)
    (hη : 0<η) (hR : 1+η<R) (hC : 0≤C) (hj : 1≤j) (hb : 0<b) (hB : 0≤B)
    (hBj : prattSeedSpreadG j 1 b≤B) (hBj1 : prattSeedSpreadG (j+1) 1 b≤B)
    (hq : (P:ℝ)^b≤(q:ℝ)) (hV : 1≤Real.log (P:ℝ))
    (hGood : ∀ y : ℕ,(q:ℝ)^(1+η)≤y → (y:ℝ)≤(q:ℝ)^R →
        |(prattProgressionPrimeCount y q:ℝ)-(y:ℝ)/((q:ℝ)*Real.log (y:ℝ))| ≤
          C*(Real.log (q:ℝ))^(-(1/20:ℝ))*((y:ℝ)/((q:ℝ)*Real.log (y:ℝ)))) :
    let Z := (P:ℝ)^(θ^j)
    let a := ⌈(q:ℝ)^(1/θ)⌉₊-1
    let u := ⌊Z⌋₊
    (q:ℝ)^(1+η)≤a → (u:ℝ)≤(q:ℝ)^R → 1≤Real.log (a:ℝ) →
    |prattFixedSpreadLift P θ (prattSeedM1Row P θ j) q-prattSeedM1Row P θ (j+1) q|≤
      (C*b^(-(1/20:ℝ))*B*(R+2)+4*B/b)*(Real.log (P:ℝ))^(-(1/20:ℝ))/(q:ℝ) := by
  dsimp only
  intro haP huP haLog
  let V := Real.log (P:ℝ)
  let Z := (P:ℝ)^(θ^j)
  let a := ⌈(q:ℝ)^(1/θ)⌉₊-1
  let u := ⌊Z⌋₊
  by_cases hRng : (q:ℝ)≤(P:ℝ)^(θ^(j+1))
  · have H := pratt_seed_companion_good_row_exact_cut P q j θ η R C hqP hP hθ hθ1 hη hR hC hj
      hRng hGood haP huP haLog
    simp only [prattSeedM1Row,if_pos hRng] at ⊢
    apply H.trans
    have hP1 : (1:ℝ)<P := by exact_mod_cast hP
    have hq1 : (1:ℝ)<q := by exact_mod_cast hqP.one_lt
    have hq0 := zero_lt_one.trans hq1
    have hqa : (q:ℝ)≤a := (show (q:ℝ)≤(q:ℝ)^(1+η) by
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le hq1.le (show (1:ℝ)≤1+η by linarith)).trans haP
    have ha1 : (1:ℝ)<a := hq1.trans_le hqa
    have hqlog := Real.log_le_log (Real.rpow_pos_of_pos (zero_lt_one.trans hP1) b) hq
    rw [Real.log_rpow (zero_lt_one.trans hP1)] at hqlog
    have halog := hqlog.trans (Real.log_le_log hq0 hqa)
    have hn := pratt_seed_companion_error_normalize V (Real.log (q:ℝ)) (Real.log (a:ℝ)) b (a:ℝ)
      hV hb hqlog halog ha1.le
    have hLa : 0<Real.log (a:ℝ) := Real.log_pos ha1
    have hCut : (q:ℝ)^(1/θ)≤Z := by
      have H := Real.rpow_le_rpow hq0.le hRng (show 0≤1/θ by positivity)
      have hpow : θ^(j+1)*(1/θ)=θ^j := by rw [pow_succ]; field_simp [hθ.ne']
      rwa [←Real.rpow_mul (zero_lt_one.trans hP1).le,hpow] at H
    have hL : 1<(q:ℝ)^(1/θ) := Real.one_lt_rpow hq1 (by positivity)
    obtain ⟨haL,_,huZ,_,hau,_⟩ := pratt_seed_integer_cell_cuts ((q:ℝ)^(1/θ)) Z hL hCut
    have haZ : (a:ℝ)≤Z := haL.le.trans hCut
    have hZP : Z≤(P:ℝ) := by
      simpa only [Z,Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hP1.le
        (pow_le_one₀ hθ.le hθ1 : θ^j≤1)
    have hQa : (P:ℝ)^b≤(a:ℝ) := hq.trans hqa
    have hQu : (P:ℝ)^b≤(u:ℝ) := hQa.trans (by exact_mod_cast hau)
    have hGa := pratt_seed_companion_G_global_band (P:ℝ) b Z (a:ℝ) j hP1 hb hQa haZ hZP
    have hGa' := pratt_seed_companion_G_global_band (P:ℝ) b Z (a:ℝ) (j+1) hP1 hb hQa haZ hZP
    have hGu := pratt_seed_companion_G_global_band (P:ℝ) b Z (u:ℝ) j hP1 hb hQu huZ hZP
    have hGu' := pratt_seed_companion_G_global_band (P:ℝ) b Z (u:ℝ) (j+1) hP1 hb hQu huZ hZP
    let G (r : ℕ) (x : ℝ) := prattSeedCompanionG r Z x
    let d := (1/b)*V^(-(1/20:ℝ))
    have hFirst : (C*Real.log (q:ℝ)^(-(1/20:ℝ)))*G j (a:ℝ)*(R+2)/(q:ℝ)≤
        C*(b^(-(1/20:ℝ))*V^(-(1/20:ℝ)))*B*(R+2)/(q:ℝ) := by
      apply div_le_div_of_nonneg_right _ hq0.le
      apply mul_le_mul_of_nonneg_right _ (by linarith)
      exact mul_le_mul (mul_le_mul_of_nonneg_left hn.1 hC) (hGa.2.trans hBj) hGa.1 (by positivity)
    have hOther : G j (a:ℝ)/(a:ℝ)/((q:ℝ)*Real.log (a:ℝ))≤B*d/(q:ℝ) := by
      rw [show G j (a:ℝ)/(a:ℝ)/((q:ℝ)*Real.log (a:ℝ))=
        (G j (a:ℝ)*(1/((a:ℝ)*Real.log (a:ℝ))))/(q:ℝ) by ring]
      exact div_le_div_of_nonneg_right (mul_le_mul (hGa.2.trans hBj) hn.2.2 (by positivity) hB) hq0.le
    have hSecond : (G j (a:ℝ)/(a:ℝ)-G j (u:ℝ)/(u:ℝ))/((q:ℝ)*Real.log (a:ℝ))≤B*d/(q:ℝ) :=
      (div_le_div_of_nonneg_right (sub_le_self _ (div_nonneg hGu.1 (by positivity)))
        (mul_nonneg hq0.le hLa.le)).trans hOther
    have hThird : (G (j+1) (a:ℝ)-G (j+1) (u:ℝ))/(q:ℝ)/Real.log (a:ℝ)≤B*d/(q:ℝ) := by
      rw [show (G (j+1) (a:ℝ)-G (j+1) (u:ℝ))/(q:ℝ)/Real.log (a:ℝ)=
        (G (j+1) (a:ℝ)-G (j+1) (u:ℝ))*(1/Real.log (a:ℝ))/(q:ℝ) by ring]
      exact div_le_div_of_nonneg_right (mul_le_mul
        ((sub_le_self _ hGu'.1).trans (hGa'.2.trans hBj1)) hn.2.1 (by positivity) hB) hq0.le
    have hFourth : 2*(G j (a:ℝ)/(a:ℝ)/Real.log (a:ℝ))/(q:ℝ)≤2*(B*d/(q:ℝ)) := by
      rw [show 2*(G j (a:ℝ)/(a:ℝ)/Real.log (a:ℝ))/(q:ℝ)=
        2*(G j (a:ℝ)/(a:ℝ)/((q:ℝ)*Real.log (a:ℝ))) by ring]
      exact mul_le_mul_of_nonneg_left hOther (by norm_num)
    exact (add_le_add (add_le_add (add_le_add hFirst hSecond) hThird) hFourth).trans_eq
      (by dsimp only [d,V]; ring)
  · rw [(pratt_seed_m1_cut_zero P θ j q hP hθ hRng).1,(pratt_seed_m1_cut_zero P θ j q hP hθ hRng).2]
    simp only [sub_zero,abs_zero]
    have hR0 : 0<R+2 := by linarith
    positivity

#print axioms pratt_seed_m1_normal_good
/-- Exceptional rows use the proved one-class sieve reciprocal envelope,
not the good-P asymptotic. -/
theorem pratt_seed_m1_bad_bound (P : ℕ) (θ b B C : ℝ) (j q : ℕ)
    (hP : 1<P) (hb : 0<b) (hθ : 0≤θ) (hθ1 : θ≤1)
    (hq : (P:ℝ)^b≤(q:ℝ)) (hB : 0≤B) (hC : 0≤C)
    (hBj : prattSeedSpreadG j 1 b≤B) (hBj1 : prattSeedSpreadG (j+1) 1 b≤B)
    (hRec : prattFixedSpreadLift P θ (fun p=>1/(p:ℝ)) q≤C/(q:ℝ)) :
    |prattFixedSpreadLift P θ (prattSeedM1Row P θ j) q-prattSeedM1Row P θ (j+1) q|≤
      B*(C+1)/(q:ℝ) := by
  have hW : 0≤prattFixedSpreadLift P θ (prattSeedM1Row P θ j) q := by
    unfold prattFixedSpreadLift
    apply Finset.sum_nonneg
    intro p hp
    split_ifs with h
    · have H := (Nat.le_of_mem_primeFactors h.1).trans (Nat.sub_le p 1)
      exact (pratt_seed_m1_row_bounds P θ b j p hP hb hθ hθ1 (hq.trans (by exact_mod_cast H)) B hB hBj).1
    · exact le_rfl
  have hX : prattFixedSpreadLift P θ (prattSeedM1Row P θ j) q≤
      B*prattFixedSpreadLift P θ (fun p=>1/(p:ℝ)) q := by
    unfold prattFixedSpreadLift
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro p hp
    split_ifs with h
    · have H := (Nat.le_of_mem_primeFactors h.1).trans (Nat.sub_le p 1)
      exact ((pratt_seed_m1_row_bounds P θ b j p hP hb hθ hθ1
        (hq.trans (by exact_mod_cast H)) B hB hBj).2).trans_eq (by ring)
    · rw [mul_zero]
  have hY := pratt_seed_m1_row_bounds P θ b (j+1) q hP hb hθ hθ1 hq B hB hBj1
  exact (abs_sub _ _).trans (by
    rw [abs_of_nonneg hW,abs_of_nonneg hY.1]
    exact (add_le_add (hX.trans (mul_le_mul_of_nonneg_left hRec hB)) hY.2).trans_eq (by ring))

#print axioms pratt_seed_m1_bad_bound

end
end Pratt
