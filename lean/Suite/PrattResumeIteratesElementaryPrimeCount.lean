import Suite.PrattResumeIteratesProfileEnvelopes
import Suite.PrattResumeLabelMertensProfile

namespace Pratt
open scoped BigOperators Classical
noncomputable section

/-- An elementary uniform lower prime-count bound at all real
cutoffs, derived from the already checked actual Mertens log-weight
profile. This is sufficient for the deterministic profile envelope. -/
theorem pratt_profile_prime_count_from_mertens (t : ℝ)
    (ht : 2*prattLabelMertensError+2≤t) :
    Real.exp (t-(2*prattLabelMertensError+1))/t≤
      ((prattProfilePrimeCut ⌊Real.exp t⌋₊).card:ℝ) := by
  let D := 2*prattLabelMertensError+1
  let B := (Finset.Icc 1 ⌊Real.exp t⌋₊).filter Nat.Prime
  let S := (Finset.Icc 1 ⌊Real.exp (t-D)⌋₊).filter Nat.Prime
  let f (p : ℕ) := Real.log (p:ℝ)/(p:ℝ)
  have E := pratt_label_mertens_error_nonneg
  have D0 : 0≤D := by dsimp [D]; linarith
  have t1 : 1≤t := by linarith
  have t0 : 0<t := by linarith
  have dt : 1≤t-D := by dsimp [D]; linarith
  have tt := abs_le.mp (pratt_label_mertens_real_profile t t1)
  have dd := abs_le.mp (pratt_label_mertens_real_profile (t-D) dt)
  have SS : S⊆B := by
    intro p hp
    obtain ⟨hI,hpP⟩ := Finset.mem_filter.mp hp
    obtain ⟨h1,h2⟩ := Finset.mem_Icc.mp hI
    have hf : ⌊Real.exp (t-D)⌋₊≤⌊Real.exp t⌋₊ :=
      Nat.floor_mono (Real.exp_le_exp.mpr (by linarith))
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨h1,h2.trans hf⟩,hpP⟩
  have E1 : (∑ p∈B \ S,f p)+(∑ p∈S,f p)=∑ p∈B,f p := Finset.sum_sdiff SS
  have eS : (∑ p∈S,f p)=prattLabelPrimeLogRealPrefix (t-D) := rfl
  have eB : (∑ p∈B,f p)=prattLabelPrimeLogRealPrefix t := rfl
  have hmass : (1:ℝ)≤∑ p∈B \ S,f p := by
    rw [eS,eB] at E1
    dsimp [D] at E1 dd
    linarith
  have hEach (p : ℕ) (hp : p∈B \ S) : f p≤t/Real.exp (t-D) := by
    obtain ⟨hB,hS⟩:=Finset.mem_sdiff.mp hp
    obtain ⟨hI,hpP⟩:=Finset.mem_filter.mp hB
    obtain ⟨h1,hTop⟩:=Finset.mem_Icc.mp hI
    have p0 : 0<(p:ℝ) := by exact_mod_cast hpP.pos
    have pTop : (p:ℝ)≤Real.exp t := (by exact_mod_cast hTop :
      (p:ℝ)≤⌊Real.exp t⌋₊).trans (Nat.floor_le (Real.exp_pos _).le)
    have pBottom : Real.exp (t-D)≤(p:ℝ) := by
      by_contra! H
      apply hS
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨h1,
        (Nat.le_floor_iff (Real.exp_pos _).le).mpr H.le⟩,hpP⟩
    have l := Real.log_le_log p0 pTop
    rw [Real.log_exp] at l
    unfold f
    exact (div_le_div_of_nonneg_right l p0.le).trans
      (div_le_div_of_nonneg_left t0.le (Real.exp_pos _) pBottom)
  have HU := Finset.sum_le_sum (s:=B \ S) hEach
  have H : (1:ℝ)≤(B.card:ℝ)*(t/Real.exp (t-D)) := by
    have HM : ((B\S).card:ℝ)≤B.card := by exact_mod_cast Finset.card_le_card Finset.sdiff_subset
    refine hmass.trans (HU.trans ?_)
    simp only [Finset.sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right HM (div_nonneg t0.le (Real.exp_pos _).le)
  have hB : B=prattProfilePrimeCut ⌊Real.exp t⌋₊ := by
    ext p
    simp only [prattProfilePrimeCut,B,Finset.mem_filter,Finset.mem_Icc]
    exact ⟨fun ⟨⟨_,h2⟩,hp⟩=>⟨⟨hp.two_le,h2⟩,hp⟩,
      fun ⟨⟨h1,h2⟩,hp⟩=>⟨⟨by omega,h2⟩,hp⟩⟩
  rw [←hB]
  apply (div_le_iff₀ t0).mpr
  rw [←mul_div_assoc] at H
  have hh := (le_div_iff₀ (Real.exp_pos _)).mp H
  simpa only [one_mul] using hh

#print axioms pratt_profile_prime_count_from_mertens
end
end Pratt
