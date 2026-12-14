import Suite.PPTV23CyclicLateProof

namespace LeanSuite.PPTSlot
open Filter
open scoped Matrix BigOperators Matrix.L2OpNorm ComplexOrder Topology
noncomputable section
variable {A : Type} [Fintype A] [DecidableEq A] [Nonempty A]
local notation "M" => Matrix A A ℂ
local notation "E" => M→ₗ[ℂ]M
local notation "J" => PPTChoi.choi

theorem clockXi_CP (G : E) (p : (J G).PosSemidef) (K : ℕ) (hK : 0<K) :
    (J (clockXi G K hK)).PosSemidef := by
  apply assembled_choi_psd
  intro i j
  unfold clockMaps
  split
  · exact mapPower0_choi_psd G p _
  · rw [choi_linear_zero]
    exact Matrix.PosSemidef.zero

theorem actual_clockXi_late_pow_ppt (G : E) (K : ℕ) (hK : 0<K) (n : ℕ) (hn : K≤n)
    (p : (J G).PosSemidef) (w : ptWord (J G)=J G) (l : ptLabel (J G)=J G) :
    (ptWord (J (mapPower0 (clockXi G K hK) n))).PosSemidef := by
  cases n with
  | zero => omega
  | succ n =>
    rw [mapPower0_succ]
    unfold clockXi
    rw [actual_clock_iterate]
    obtain ⟨pp,ww,_⟩ := actual_clock_late_ppt G K hK (n+1) hn p w l
    rwa [ww]

theorem actual_cyclic_one_eventually_PPT (G : E) (m : ℕ) (hm : 0<m) (gamma : ℝ) (hg : 0<gamma)
    (p : (J G).PosSemidef) (w : ptWord (J G)=J G) (l : ptLabel (J G)=J G)
    (u : G 1=1) (t : ∀ X,(G X).trace=X.trace) :
    ∀ᶠ K : ℕ in atTop, ∀ hK : 0<K,
      (ptWord (J (resetMap (clockXi G K hK) depolarizeMap
        (sourceClockRate K m) gamma 1))).PosDef := by
  let η : ℝ := 1/(2*(m:ℝ))
  have η0 : 0<η := by
    have p : 0<(m:ℝ) := by exact_mod_cast hm
    dsimp [η]
    positivity
  have b : (0:ℝ)<Fintype.card A := by exact_mod_cast Fintype.card_pos
  obtain ⟨K0,hh⟩ := fast_clock_positive_reset_margin η (Fintype.card A:ℝ) gamma η0 b hg
  filter_upwards [eventually_ge_atTop K0] with K h
  intro hK
  haveI : Nonempty (Σ _ : Fin K,A) := by
    obtain ⟨a⟩ := (inferInstance : Nonempty A)
    exact ⟨⟨⟨0,hK⟩,a⟩⟩
  have hi : Fintype.card (Σ _ : Fin K,A)=K*Fintype.card A := by simp [Fintype.card_sigma]
  let F := clockXi G K hK
  have tp : ∀ X,(F X).trace=X.trace := (actual_clock_bistochastic G K hK 1 u t).2
  have mj := hh K h
  apply poisson_late_pt_noise_margin F (sourceClockRate K m) gamma (by
    change 0≤(K:ℝ)*(1+η); positivity) K (clockXi_CP G p K hK) tp
    (fun i hI => actual_clockXi_late_pow_ppt G K hK i hI p w l)
  rw [hi]
  push_cast
  convert mj using 1
  dsimp [sourceClockRate,η]
  rw [mul_comm (K:ℝ) (1+1/(2*(m:ℝ)))]

#print axioms actual_cyclic_one_eventually_PPT
end
end LeanSuite.PPTSlot
