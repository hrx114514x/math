import Suite.PrattResumeIteratesSeedChoiceSuccess
import Suite.PrattResumeEulerLateGenuineStripe

namespace Pratt
open Classical
noncomputable section
set_option maxHeartbeats 5000000

/-- A good sample point outside the one amplification failure set
supplies every original in-range stripe simultaneously. -/
theorem pratt_iterates_seed_all_choices_success (S : Finset ℕ) (X B K n : ℕ) (H : ℕ → Prop)
    (hn : n∈S) (hN : n∉prattIteratesSeedFailure S X B K H)
    (d J r k : ℕ) (hd : 2≤d) (hJ : 0<J) (hB : d*J≤B) (hr : r<J) (hk : 2≤k) (hK : k≤K) (hkH : H k) :
    ∃ p∈n.primeFactors, PrattIteratesSeedAt X ⟨d,J,r,k⟩ k p := by
  have he : (⟨d,J,r,k⟩ : PrattIteratesSeedChoice)∈prattIteratesSeedChoices B K H :=
    (pratt_iterates_seed_choices_mem B K H _).mpr ⟨hd,hJ,hB,hr,hk,hK,hkH⟩
  by_contra! h
  exact hN (Finset.mem_filter.mpr ⟨hn,⟨d,J,r,k⟩,he,by rintro ⟨p,hp,hSucc⟩; exact h p hp hSucc⟩)

/-- In particular this gives the exact peak-time seed used in the
proved late lower theorem. Integer and sampled-prime outcomes are
handled by the same choice success predicate. -/
theorem pratt_iterates_late_seed_of_amplification (S : Finset ℕ)
    (n X K : ℕ) (T ε : ℝ) (H : ℕ → Prop) (hn : 0<n) (hnS : n∈S)
    (hT : 2≤T) (hTK : ⌊T⌋₊≤K) (hAccept : H ⌊T⌋₊)
    (hN : n∉prattIteratesSeedFailure S X ⌊Real.exp ((1-ε/4)*T)⌋₊ K H) :
    PrattEulerLateStripeSeed n X T ε := by
  apply (pratt_euler_late_genuine_stripe_iff n X T ε hn).mp
  intro q hq hCut
  dsimp only
  intro r hr
  let Y := Real.exp ((1-ε/4)*T)
  let J := ⌊Y/(q:ℝ)⌋₊
  let k := ⌊T⌋₊
  have hq0 : (0:ℝ)<q := by exact_mod_cast hq.pos
  have hJ : 0<J := by change r<J at hr; omega
  have hB : q*J≤⌊Y⌋₊ := by
    apply (Nat.le_floor_iff (Real.exp_pos _).le).mpr
    have HH : (J:ℝ)≤Y/(q:ℝ) := Nat.floor_le (by positivity)
    have HH' := (le_div_iff₀ hq0).mp HH
    simpa only [Nat.cast_mul,mul_comm (q:ℝ)] using HH'
  have hk : 2≤k := (Nat.le_floor_iff (by linarith)).mpr (by simpa using hT)
  obtain ⟨p,hp,i,hi,hC⟩ :=
    pratt_iterates_seed_all_choices_success S X ⌊Y⌋₊ K n H hnS hN q J r k
      hq.two_le hJ hB hr hk hTK hAccept
  exact ⟨i,hi,p,hp,hC⟩

#print axioms pratt_iterates_late_seed_of_amplification
end
end Pratt

