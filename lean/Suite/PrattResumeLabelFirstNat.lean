import Suite.PrattResumeLabelFirstRecurrence

namespace Pratt
open Filter
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 3500000

/-- Equation (first) for every integer endpoint N≥2. The hypothesis H is
explicit, and every count, cutoff extension and dyadic gluing is actual. -/
theorem pratt_labels_first_moment_nat (H : PrattLabelsExternalH) (a : ℝ)
    (ha : 0<a) (ha' : a<1/2) :
    ∃ K : ℝ,0<K ∧ ∀ N : ℕ,2≤N →
      ∀ f : ℕ→ℝ, (∀ q,q.Prime→|f q|≤Real.log (q:ℝ)) →
        |prattLabelFirstResidual N f|≤K*(N:ℝ)*(Real.log (N:ℝ))^(-a) := by
  obtain ⟨K,hK,HK⟩:=pratt_label_first_residual_recurrence H a ha ha'
  obtain ⟨N₀,hN₀⟩:=eventually_atTop.mp HK
  let Φ (n : ℕ) := (n:ℝ)*(Real.log (n:ℝ))^(-a)
  let P (n : ℕ) := (n:ℝ)*Real.log (n:ℝ)+
    ((n:ℝ)/Real.log (n:ℝ))*(2*(Real.log (n:ℝ)+4*Real.log 2))
  let B := ∑ n∈Finset.Icc 2 (2*N₀+4),P n/Φ n
  let C := 3*(K+4)+B+1
  have hΦ (n : ℕ) (hn : 2≤n) : 0<Φ n := by
    unfold Φ
    have H : (1:ℝ)<n := by exact_mod_cast (show 1<n by omega)
    exact mul_pos (by linarith) (Real.rpow_pos_of_pos (Real.log_pos H) _)
  have hP (n : ℕ) (hn : 2≤n) : 0≤P n := by
    have H : (1:ℝ)<n := by exact_mod_cast (show 1<n by omega)
    have HL := Real.log_pos H
    have HS := Real.log_pos (show (1:ℝ)<2 by norm_num)
    unfold P
    positivity
  have hB : 0≤B := Finset.sum_nonneg (fun n hn=>by
    have h := (Finset.mem_Icc.mp hn).1
    exact div_nonneg (hP n h) (hΦ n h).le)
  have hC : 0<C := by unfold C; linarith
  refine ⟨C,hC,?_⟩
  suffices HS : ∀ N : ℕ,2≤N → ∀ f : ℕ→ℝ,
      (∀ q,q.Prime→|f q|≤Real.log (q:ℝ)) → |prattLabelFirstResidual N f|≤C*Φ N by
    intro N hN f hf
    exact (HS N hN f hf).trans_eq (by unfold Φ; ring)
  intro N
  induction N using Nat.strong_induction_on with
  | h N IH =>
    intro hN f hf
    let X := N/2
    have hNpos : 0<N := by omega
    have hNφ := hΦ N hN
    by_cases hLarge : 2*N₀+4<N
    · have hX₂ : 2≤X := by dsimp [X]; omega
      have hXn : X<N := by dsimp [X]; omega
      have hXN : N₀≤X := by dsimp [X]; omega
      have hLo : 2*X≤N := by dsimp [X]; have J := Nat.div_mul_le_self N 2; omega
      have hHi : N≤2*X+1 := by
        dsimp [X]
        have J := Nat.mod_add_div N 2
        have J' := Nat.mod_lt N (by decide : 0<2)
        omega
      obtain ⟨hU,Hrec⟩:=hN₀ X hXN
      obtain ⟨_,_,Htip,Hcontr⟩:=pratt_label_first_half_arithmetic X N hLo hHi hU a ha ha'
      have H := Hrec N hLo hHi f hf
      have HT := pratt_label_first_prefix_half_step N (by omega) f hf
      change |prattLabelFirstResidual N f-prattLabelFirstResidual X f|≤
        K*(X:ℝ)*(Real.log (X:ℝ))^(-a)+
        |prattLabelFirstPrefix N f-prattLabelFirstPrefix X f-prattLabelFirstDyad X f| at H
      have HX : |prattLabelFirstResidual N f-prattLabelFirstResidual X f|≤(K+4)*Φ X := by
        exact (H.trans (add_le_add_left (HT.trans Htip) _)).trans_eq (by unfold Φ; ring)
      have Hcon : Φ X≤(3/4)*Φ N := Hcontr
      have Hsmall := IH X hXn hX₂ f hf
      rw [show prattLabelFirstResidual N f= (prattLabelFirstResidual N f-prattLabelFirstResidual X f)+
        prattLabelFirstResidual X f by ring]
      refine (abs_add_le _ _).trans ((add_le_add HX Hsmall).trans ?_)
      calc
        _ = (K+4+C)*Φ X := by ring
        _ ≤ (K+4+C)*((3/4)*Φ N) := mul_le_mul_of_nonneg_left Hcon (by linarith)
        _ = ((K+4+C)*(3/4))*Φ N := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (by unfold C; linarith) hNφ.le
    · have hNB : N∈Finset.Icc 2 (2*N₀+4) := Finset.mem_Icc.mpr ⟨hN,by omega⟩
      have hBase : P N/Φ N≤B := Finset.single_le_sum
        (f:=fun n=>P n/Φ n) (fun n hn=>by
          have h := (Finset.mem_Icc.mp hn).1
          exact div_nonneg (hP n h) (hΦ n h).le) hNB
      have hLg : 0<Real.log (N:ℝ) := Real.log_pos (by exact_mod_cast (show 1<N by omega))
      have hMain : |prattLabelFirstMain N f|≤
          ((N:ℝ)/Real.log (N:ℝ))*(2*(Real.log (N:ℝ)+4*Real.log 2)) := by
        unfold prattLabelFirstMain
        rw [abs_mul,abs_of_nonneg (div_nonneg (Nat.cast_nonneg N) hLg.le)]
        exact mul_le_mul_of_nonneg_left (pratt_label_prime_child_model_rough N hNpos f hf)
          (div_nonneg (Nat.cast_nonneg N) hLg.le)
      have H : |prattLabelFirstResidual N f|≤P N := by
        unfold prattLabelFirstResidual
        exact (abs_sub _ _).trans (add_le_add (pratt_label_first_prefix_rough N (by omega) f hf) hMain)
      exact H.trans (((div_le_iff₀ hNφ).mp hBase).trans
        (mul_le_mul_of_nonneg_right (by unfold C; linarith) hNφ.le))

#print axioms pratt_labels_first_moment_nat
end
end Pratt
