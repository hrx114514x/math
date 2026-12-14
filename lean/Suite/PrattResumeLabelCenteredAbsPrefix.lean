import Suite.PrattResumeLabelCenteredDyadPartition
import Suite.PrattResumeLabelCenteredPowerPrefix

namespace Pratt
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 3000000

theorem pratt_label_centered_abs_prefix (D β : ℝ) (hD : 0≤D) (hβ : 0≤β) (hβ' : β<1) :
    ∃ K : ℝ,0<K ∧ ∀ (g : ℕ→ℝ) (c : ℝ),(∀ q,q.Prime→|g q|≤1)→|c|≤8→
      (∀ t,0≤t→prattLabelCenteredActualMoment g c t≤D*(1+t)^(1-β)) →
      ∀ u : ℝ,0≤u→
      (∑ q∈prattLabelExpPrimeCut u,|prattLabelCentered g c q|/((q:ℝ)-1))≤
        K*(1+u)^(1-β/2) := by
  let L := Real.log 2
  let δ := β/2
  let C := 2*Real.sqrt (16*L*D)
  let B := C*L^(-δ)
  let A := (1+1/(1-δ))*(1/L+2)^(1-δ)
  let E := 12*(2/L+8)
  have hL : 0<L := Real.log_pos (by norm_num)
  have hL₁ : L≤1 := by unfold L; linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have hL₀ : (1/2:ℝ)≤L := by
    have H := Real.log_le_sub_one_of_pos (show (0:ℝ)<2⁻¹ by norm_num)
    rw [Real.log_inv] at H
    unfold L
    linarith
  have hδ : 0≤δ := by unfold δ; linarith
  have hδ' : δ<1 := by unfold δ; linarith
  have hE : 0<E := by unfold E; positivity
  have hB : 0≤B := by unfold B C; positivity
  have hδ₀ : 0<1-δ := by linarith
  have hA : 0≤A := by unfold A; positivity
  refine ⟨2*(E+B*A),by positivity,?_⟩
  intro g c hg hc hM u hu
  let P := prattLabelExpPrimeCut u
  let Q := (Finset.Icc 1 4).filter Nat.Prime
  let N := ⌊u/L⌋₊+1
  let I := Finset.Icc 2 (N-1)
  let f (q : ℕ) := |prattLabelCentered g c q|/(q:ℝ)
  have hF (q : ℕ) : 0≤f q := div_nonneg (abs_nonneg _) (Nat.cast_nonneg _)
  have hPow (i : ℕ) : Real.log (((2:ℕ)^i:ℕ):ℝ)=(i:ℝ)*L := by
    unfold L
    rw [Nat.cast_pow,Nat.cast_ofNat,Real.log_pow]
  have hSplit := pratt_label_centered_actual_dyad_partition u hu f hF
  change (∑ q∈P,f q)≤(∑ q∈Q,f q)+
    ∑ i∈Finset.Icc 2 ⌊u/L⌋₊,∑ q∈prattLabelCenteredPrimeDyad (((2:ℕ)^i:ℕ):ℝ),f q at hSplit
  have hSmall : (∑ q∈Q,f q)≤E := by
    have hpt (q : ℕ) (hq : q∈Q) : f q≤3*(2/L+8) := by
      obtain ⟨hqI,hqP⟩:=Finset.mem_filter.mp hq
      have hq2 : 1≤(q:ℝ) := by exact_mod_cast hqP.one_lt.le
      have H₀ := div_le_self (abs_nonneg (prattLabelCentered g c q)) hq2
      have H₁ := pratt_label_centered_actual_pointwise g c hg hc q hqP
      have H₂ : Real.log (q:ℝ)≤3 := by
        have H := Real.log_le_log (by positivity : (0:ℝ)<4) (le_refl (4:ℝ))
        have HL := Real.log_le_log (by exact_mod_cast hqP.pos)
          (by exact_mod_cast (Finset.mem_Icc.mp hqI).2 : (q:ℝ)≤4)
        linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4)]
      exact H₀.trans (H₁.trans ((mul_le_mul_of_nonneg_left H₂ (by positivity)).trans_eq (mul_comm _ _)))
    have hCard : Q.card≤4 :=
      (Finset.card_filter_le _ _).trans_eq (by rw [Nat.card_Icc] <;> norm_num)
    refine (Finset.sum_le_sum hpt).trans ?_
    rw [Finset.sum_const,nsmul_eq_mul]
    have H : (Q.card:ℝ)≤4 := by exact_mod_cast hCard
    exact (mul_le_mul_of_nonneg_right H (by positivity)).trans_eq (by unfold E; ring)
  have hDyad (i : ℕ) (hi : 2 ≤ i) :
      (∑ q∈prattLabelCenteredPrimeDyad (((2:ℕ)^i:ℕ):ℝ),f q) ≤ B*((i:ℝ)+1)^(-δ) := by
    let X := (((2:ℕ)^i:ℕ):ℝ)
    have hX : 3≤X := by
      have H : (2:ℕ)^2≤2^i := (Nat.pow_le_pow_iff_right (by decide : 1<(2:ℕ))).mpr hi
      change (3:ℝ)≤(((2:ℕ)^i:ℕ):ℝ)
      exact_mod_cast (show 3≤(2:ℕ)^i by omega)
    have hLogX : 1≤Real.log X := by
      unfold X
      rw [hPow]
      have H : 2≤(i:ℝ) := by exact_mod_cast hi
      nlinarith [mul_nonneg (sub_nonneg.mpr H) (sub_nonneg.mpr hL₀)]
    have hReal : 0≤Real.log (2*X) := Real.log_nonneg (by linarith)
    have H := (pratt_label_centered_signed_dyad X hX hLogX g c D β hD hβ hβ'.le (hM _ hReal)).2
    rw [show -β/2=-δ by unfold δ; ring] at H
    change _≤C*(1+Real.log X)^(-δ) at H
    refine H.trans ?_
    have hP : 0<((i:ℝ)+1)*L := by positivity
    have HH : ((i:ℝ)+1)*L≤1+Real.log X := by
      unfold X
      rw [hPow]
      linarith
    calc
      _ ≤ C*(((i:ℝ)+1)*L)^(-δ) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hP HH (neg_nonpos.mpr hδ)) (by unfold C; positivity)
      _ = _ := by
        unfold B
        rw [Real.mul_rpow (by positivity) hL.le]
        ring
  have hIdx : Finset.Icc 2 ⌊u/L⌋₊ ⊆ Finset.range N := by
    intro i hi
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hi).2)
  have hSum :
      (∑ i∈Finset.Icc 2 ⌊u/L⌋₊, ∑ q∈prattLabelCenteredPrimeDyad (((2:ℕ)^i:ℕ):ℝ),f q)≤
        B*A*(1+u)^(1-δ) := by
    refine (Finset.sum_le_sum (fun i hi=>hDyad i (Finset.mem_Icc.mp hi).1)).trans ?_
    rw [←Finset.mul_sum]
    have hIdxS : (∑ i∈Finset.Icc 2 ⌊u/L⌋₊,((i:ℝ)+1)^(-δ))≤∑ i∈Finset.range N,((i:ℝ)+1)^(-δ) :=
      Finset.sum_le_sum_of_subset_of_nonneg hIdx (fun i _ _=>Real.rpow_nonneg (by positivity) _)
    have H := pratt_label_antitone_power_prefix_from_one δ hδ hδ' N
    have hN : 1+(N:ℝ)≤(1/L+2)*(1+u) := by
      have H₀ : (⌊u/L⌋₊:ℝ)≤u/L := Nat.floor_le (by positivity)
      unfold N
      push_cast
      have hh : u/L=u*(1/L) := by ring
      calc
        _ ≤ 2+u/L := by linarith only [H₀]
        _ = 2+u*(1/L) := by rw [hh]
        _ ≤ (1/L+2)*(1+u) := by nlinarith only [hu, show 0≤1/L by positivity]
    have hNpow := Real.rpow_le_rpow (show 0≤1+(N:ℝ) by positivity) hN (show 0≤1-δ by linarith)
    refine (mul_le_mul_of_nonneg_left (hIdxS.trans (H.trans
      (mul_le_mul_of_nonneg_right hNpow (by positivity)))) hB).trans_eq ?_
    rw [Real.mul_rpow (by positivity) (by linarith)]
    unfold A
    ring
  have hAll : (∑ q∈P,f q)≤(E+B*A)*(1+u)^(1-δ) := by
    refine (hSplit.trans (add_le_add hSmall hSum)).trans ?_
    have H : 1≤(1+u)^(1-δ) := by
      simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_le (by linarith : 1≤1+u)
        (by linarith : 0≤1-δ)
    exact (add_le_add_right (le_mul_of_one_le_right hE.le H) _).trans_eq (by ring)
  calc
    _ ≤ 2*(∑ q∈P,f q) := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro q hq
      have hq₂ : (2:ℝ)≤q := by exact_mod_cast (Finset.mem_filter.mp hq).2.two_le
      have hq₀ : (0:ℝ)<q := by linarith
      calc
        _ ≤ |prattLabelCentered g c q|/((q:ℝ)/2) :=
          div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) (by linarith)
        _ = _ := by unfold f; ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left hAll (by norm_num)).trans_eq (by unfold δ; ring)

#print axioms pratt_label_centered_abs_prefix
end
end Pratt
