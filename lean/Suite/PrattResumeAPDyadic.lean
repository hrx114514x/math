import Suite.PrattResumeAPUnion

namespace Pratt
open scoped BigOperators
noncomputable section

/-- There is one genuine exceptional set per prime dyad such that every
    power-of-two multiplier dyad in the middle scale satisfies the AP bound
    off the set, including the source's entire simultaneous quantifier. -/
theorem pratt_manuscript_AP_power_two :
    ∃ B A : ℝ, 10 < B ∧ 0 < A ∧ ∀ (Q : ℕ) (η : ℝ),
      Real.exp (10000 + Real.exp 2) ≤ (Q:ℝ) → 0 < η → η ≤ 1/4 →
      let ℓ := Real.log (Q:ℝ)
      let U := Real.log ℓ
      let H := η*ℓ/U
      22*U^2 ≤ η*ℓ →
      ∃ E : Finset ℕ, (E.card:ℝ) ≤ (Q:ℝ)*Real.exp (-H/2) ∧
        ∀ j < Q, (Q+1+j).Prime → j ∉ E → ∀ i : ℕ,
          let M : ℕ := 2^i
          let v := Real.log (M:ℝ)
          B*U ≤ v → v ≤ 2*ℓ →
          (dyadicPrimeSuccessorCount M (Q+1+j):ℝ) ≤
            A*(M:ℝ)*((1+H/v)/ℓ+1/(v*(1+Real.log (v/U))^2)) := by
  classical
  obtain ⟨B,A,hB,hA,hAP⟩ := pratt_manuscript_AP_simultaneous
  refine ⟨B,A,hB,hA,?_⟩
  intro Q η hQ hη hη'
  dsimp only
  intro hUscale
  let ℓ := Real.log (Q:ℝ)
  let U := Real.log ℓ
  let H := η*ℓ/U
  let Is := (Finset.range (⌊4*ℓ⌋₊+1)).image (fun i => (2:ℕ)^i)
  let I : Finset ℕ := Is.filter (fun (M : ℕ) => B*U ≤ Real.log (M:ℝ) ∧ Real.log (M:ℝ) ≤ 2*ℓ)
  have hL : 1 ≤ ℓ := by
    have hQ' : 0 < (Q:ℝ) := (Real.exp_pos _).trans_le hQ
    have hc := Real.log_le_log (Real.exp_pos (10000 + Real.exp 2)) hQ
    rw [Real.log_exp] at hc
    linarith [Real.exp_pos 2]
  have hI' : (I.card:ℝ) ≤ 5*ℓ := by
    have hIF := Finset.card_filter_le Is (fun (M : ℕ) => B*U ≤ Real.log (M:ℝ) ∧
      Real.log (M:ℝ) ≤ 2*ℓ)
    have hIs : Is.card ≤ ⌊4*ℓ⌋₊+1 := by
      unfold Is
      exact Finset.card_image_le.trans_eq (Finset.card_range _)
    have hIF' : (I.card:ℝ) ≤ ((⌊4*ℓ⌋₊:ℕ):ℝ)+1 := by
      exact_mod_cast hIF.trans hIs
    linarith [Nat.floor_le (show 0≤4*ℓ by positivity)]
  have hI (M : ℕ) (hM : M ∈ I) : 0 < M ∧ B*U ≤ Real.log (M:ℝ) ∧
      Real.log (M:ℝ) ≤ 2*ℓ := by
    obtain ⟨hm, hbounds⟩ := Finset.mem_filter.mp hM
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hm
    exact ⟨by positivity,hbounds⟩
  let Bad (M : ℕ) := (Finset.range Q).filter (fun j => (Q+1+j).Prime ∧
        A*(M:ℝ)*((1+H/Real.log (M:ℝ))/ℓ+
          1/(Real.log (M:ℝ)*(1+Real.log (Real.log (M:ℝ)/U))^2)) <
            (dyadicPrimeSuccessorCount M (Q+1+j):ℝ))
  refine ⟨I.biUnion Bad,hAP Q η I hQ hη hη' hUscale hI' hI,?_⟩
  intro j hj hJP hjE i
  intro hiLo hiHi
  have log2lo : (1/2:ℝ)≤Real.log 2 := by
    have HH := Real.log_le_sub_one_of_pos (show (0:ℝ)<2⁻¹ by norm_num)
    rw [Real.log_inv] at HH
    linarith
  have hiid : Real.log (((2:ℕ)^i:ℕ):ℝ) = (i:ℝ)*Real.log 2 := by
    rw [Nat.cast_pow,Nat.cast_ofNat,Real.log_pow]
  have hiC : (i:ℝ)≤4*ℓ := by
    have h₁ := mul_le_mul_of_nonneg_left log2lo (show 0≤(i:ℝ) by positivity)
    rw [hiid] at hiHi
    linarith
  have hiF : i≤⌊4*ℓ⌋₊ := (Nat.le_floor_iff (show 0≤4*ℓ by positivity)).mpr hiC
  have hiI : (2:ℕ)^i ∈ I :=
    Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr (by omega),rfl⟩,hiLo,hiHi⟩
  apply le_of_not_gt
  intro hbad
  apply hjE
  exact Finset.mem_biUnion.mpr ⟨_,hiI,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj,hJP,hbad⟩⟩

#print axioms pratt_manuscript_AP_power_two
end
end Pratt
