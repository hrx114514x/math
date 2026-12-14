import Suite.PrattResumeInitialHeightTypicalTransfer

namespace Pratt
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 2200000

theorem pratt_known_prime_height_tail_mass (C T : ℝ) (M N₀ : ℕ)
    (hT : 4≤T) (hN : (N₀:ℝ)≤Real.exp T)
    (H : ∀ N≥N₀, ((prattFullHeightExceptions N C).card:ℝ)≤
      (N:ℝ)*(95/(Real.log (N:ℝ))^3)) :
    (∑ p∈prattLargeBadPrimeFactors M C T,1/(p:ℝ))≤6080/T := by
  classical
  let k := ⌊T/2⌋₊
  let I := Finset.Icc k (Nat.log 2 M)
  let E := prattLargeBadPrimeFactors M C T
  let S (i : ℕ) := E.filter (fun p=>(2:ℕ)^i<p ∧ p≤(2:ℕ)^(i+1))
  have hT0 : 0≤T := by linarith
  have hTp : 0<T := by linarith
  have hFloor : (k:ℝ)≤T/2 := Nat.floor_le (by positivity)
  have hFloor2 : T/2<(k:ℝ)+1 := Nat.lt_floor_add_one _
  have hk : 1≤k := by
    have h : (1:ℝ)≤k := by
      by_contra! hh
      have hklt : k<1 := by exact_mod_cast hh
      have hk' : k=0 := by omega
      simp [hk'] at hFloor2
      linarith
    exact_mod_cast h
  have h₂ : Real.log 2≤1 := by linarith [Real.log_two_lt_d9]
  have h₂' : (1/2:ℝ)≤Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hCover : E⊆I.biUnion S := by
    intro p hp
    obtain ⟨hP,hYp⟩:=Finset.mem_filter.mp hp
    obtain ⟨hpI,_,_⟩:=Finset.mem_filter.mp hP
    obtain ⟨hp17,hpM⟩:=Finset.mem_Icc.mp hpI
    let i := Nat.log 2 (p-1)
    have h₁ : (2:ℕ)^i≤p-1 := Nat.pow_log_le_self _ (by omega)
    have h₂p : p-1<(2:ℕ)^(i+1) := Nat.lt_pow_succ_log_self (by decide : 1<2) _
    have hP' : p≤(2:ℕ)^(i+1) := by omega
    have hM : i≤Nat.log 2 M := Nat.log_mono_right (by omega)
    have hUp : Real.exp T≤(2:ℝ)^(i+1) := hYp.trans (by exact_mod_cast hP')
    have hL := Real.log_le_log (Real.exp_pos T) hUp
    rw [Real.log_exp,Real.log_pow] at hL
    push_cast at hL
    have hL' := mul_le_mul_of_nonneg_left h₂ (show 0≤(i:ℝ)+1 by positivity)
    have hKi : k ≤ i := by
      have HI : (k:ℝ)≤ i := by linarith only [hFloor,hL,hL',hT]
      exact_mod_cast HI
    exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_Icc.mpr ⟨hKi,hM⟩,
      Finset.mem_filter.mpr ⟨hp,by omega,hP'⟩⟩
  have hRow (i : ℕ) (hi : i∈I) :
      (∑ p∈S i,1/(p:ℝ))≤1520/((i:ℝ)+1)^2 := by
    by_cases hS : (S i).Nonempty
    · obtain ⟨p,hp⟩:=hS
      let N := (2:ℕ)^(i+1)
      let v := (i:ℝ)+1
      have hUP : p≤N := (Finset.mem_filter.mp hp).2.2
      have hpY : Real.exp T≤(p:ℝ) := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
      have hUPR : (p:ℝ)≤(N:ℝ) := by exact_mod_cast hUP
      have hNFR : (N₀:ℝ)≤(N:ℝ) := hN.trans (hpY.trans hUPR)
      have hNF : N₀≤N := by exact_mod_cast hNFR
      have hSS : S i ⊆ prattFullHeightExceptions N C := by
        intro q hq
        obtain ⟨hqI,_,hqN⟩:=Finset.mem_filter.mp hq
        obtain ⟨hqR,hqPrime,hqHeight⟩:=Finset.mem_filter.mp (Finset.mem_filter.mp hqI).1
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hqR).1,hqN⟩,hqPrime,hqHeight⟩
      have hN' : (N:ℝ)=(2:ℝ)^(i+1) := by exact_mod_cast (rfl : N=(2:ℕ)^(i+1))
      have Hn := (show ((S i).card:ℝ)≤(prattFullHeightExceptions N C).card by
        exact_mod_cast Finset.card_le_card hSS).trans (H N hNF)
      have hV : 1≤v := by dsimp [v]; linarith [show 0≤(i:ℝ) by positivity]
      have hVp : 0<v := by linarith
      have hLg : (v/2)^3≤(Real.log (N:ℝ))^3 := by
        apply pow_le_pow_left₀ (by positivity)
        rw [hN',Real.log_pow]
        push_cast
        change v/2 ≤ v*Real.log 2
        have HH := mul_le_mul_of_nonneg_left h₂' hVp.le
        linarith
      have hh : (95:ℝ)/(Real.log (N:ℝ))^3≤95/(v/2)^3 :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity) hLg
      have hpw : 0<(2:ℝ)^i := by positivity
      calc
        _ ≤ ∑ _p∈S i,1/(2:ℝ)^i := by
          apply Finset.sum_le_sum
          intro q hq
          exact one_div_le_one_div_of_le hpw
            (by exact_mod_cast (Finset.mem_filter.mp hq).2.1.le)
        _ = ((S i).card:ℝ)/(2:ℝ)^i := by simp [div_eq_mul_inv]
        _ ≤ ((N:ℝ)*(95/(Real.log (N:ℝ))^3))/(2:ℝ)^i :=
          div_le_div_of_nonneg_right Hn hpw.le
        _ = 2*(95/(Real.log (N:ℝ))^3) := by rw [hN',pow_succ,mul_assoc,mul_div_cancel_left₀ _ hpw.ne']
        _ ≤ 2*(95/(v/2)^3) := mul_le_mul_of_nonneg_left hh (by norm_num)
        _ = 1520/v^3 := by ring
        _ ≤ 1520/v^2 := by
          apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
          have hz := mul_le_mul_of_nonneg_left hV (show 0≤v^2 by positivity)
          nlinarith only [hz]
    · rw [Finset.not_nonempty_iff_eq_empty.mp hS,Finset.sum_empty]
      positivity
  let Is := I.image (fun i=>i+1)
  have hIs : Is⊆Finset.Icc (k+1) (Nat.log 2 M+1) := by
    intro z hz
    obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hz
    obtain ⟨h1,h2⟩:=Finset.mem_Icc.mp hi
    exact Finset.mem_Icc.mpr ⟨by omega,by omega⟩
  have hSum : (∑ i∈I,1/((i:ℝ)+1)^2)≤1/(k:ℝ) := by
    calc
      _ = ∑ j∈Is,1/(j:ℝ)^2 := by
        rw [Finset.sum_image (by intro a ha b hb H; omega)]
        push_cast
        rfl
      _ ≤ ∑ j∈Finset.Icc (k+1) (Nat.log 2 M+1),1/(j:ℝ)^2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hIs (fun _ _ _=>by positivity)
      _ ≤ _ := by
        have H := pratt_reciprocal_square_interval (k+1) (Nat.log 2 M+1) (by omega)
        push_cast at H
        simpa using H
  calc
    _ ≤ ∑ p∈I.biUnion S,1/(p:ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg hCover (fun _ _ _=>by positivity)
    _ ≤ ∑ i∈I,∑ p∈S i,1/(p:ℝ) :=
      pratt_biUnion_nonneg_sum _ _ _ (fun p=>by positivity)
    _ ≤ ∑ i∈I,1520/((i:ℝ)+1)^2 := Finset.sum_le_sum hRow
    _ = 1520*(∑ i∈I,1/((i:ℝ)+1)^2) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun _ _=>by ring)
    _ ≤ 1520*(1/(k:ℝ)) := mul_le_mul_of_nonneg_left hSum (by norm_num)
    _ = 1520/(k:ℝ) := by ring
    _ ≤ _ := by
      have hkR : 0<(k:ℝ) := by exact_mod_cast (show 0<k by omega)
      apply (div_le_div_iff₀ hkR hTp).mpr
      linarith only [hT,hFloor2]

#print axioms pratt_known_prime_height_tail_mass
end
end Pratt
