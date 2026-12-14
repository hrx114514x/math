import Suite.FKSSamplingCapacityDeficitMixWidth

namespace FKS
open LeanSuite.SamplingThinning
set_option maxHeartbeats 3800000
set_option linter.unusedSectionVars false

variable {V E : Type} [DecidableEq V] [Fintype V] [LinearOrder E] [Fintype E]

private theorem halvings_index_bound (b : ℚ) (B : ℕ) : samplingHalvings b B≤B := by
  induction B generalizing b with
  | zero => simp [samplingHalvings]
  | succ B ih =>
    rw [samplingHalvings]
    split
    · omega
    · exact Nat.succ_le_succ (ih _)

private theorem update_index_bound (ed : E→Finset V) (y : E→ℚ) (L : List (SamplingAtom E))
    (n B : ℕ) (e₀ : E) (m : Finset E) (i : ℕ)
    (h : samplingDeterministicUpdate ed y L n B e₀=some (m,i)) : i≤B := by
  unfold samplingDeterministicUpdate at h
  dsimp only at h
  split at h
  · contradiction
  · split at h
    · injection h with h'
      have hh := congrArg Prod.snd h'
      dsimp only at hh
      rw [← hh]
      exact halvings_index_bound _ _
    · contradiction

/-- Valid for the literal nonadaptive loop, even without invoking the
oracle quality proof: selected exact line-search indices do not exceed fuel. -/
theorem sampling_deterministic_actual_series_width (ed : E→Finset V) (y : E→ℚ)
    (n B N k : ℕ) (e₀ : E) (L : List (SamplingAtom E))
    (hD : ∀ p∈L,dyadic k p.1) (hL : ∀ p∈L,0≤p.1∧p.1≤1) :
    ∀ z∈samplingSeriesAmounts L (samplingDeterministicRun ed y n B e₀ N L),
      denominatorGrid (2^(k+B*N)) z∧0≤z∧z≤1 := by
  have hsum : ((samplingDeterministicRun ed y n B e₀ N L).map Prod.snd).sum≤B*N := by
    clear hD hL
    induction N generalizing L with
    | zero => simp [samplingDeterministicRun]
    | succ N ih =>
      cases h : samplingDeterministicUpdate ed y L n B e₀ with
      | none => simp [samplingDeterministicRun,h]
      | some mi =>
        obtain ⟨m,i⟩ := mi
        have hB := update_index_bound ed y L n B e₀ m i h
        have hN := ih (mixLaw m ((1/2:ℚ)^i) L)
        simp only [samplingDeterministicRun,h,List.map_cons,List.sum_cons,Nat.mul_succ]
        omega
  intro z hz
  obtain ⟨hG,h0,h1⟩ := sampling_series_amounts_width L k hD hL _ z hz
  exact ⟨denominatorGrid_multiple (pow_dvd_pow 2 (Nat.add_le_add_left hsum _)) hG,h0,h1⟩

theorem sampling_deterministic_roots_raw_grid (ed : E→Finset V) (y : E→ℚ)
    (n B N k : ℕ) (e₀ : E) (L : List (SamplingAtom E))
    (hD : ∀ p∈L,dyadic k p.1) (hL : ∀ p∈L,0≤p.1∧p.1≤1) (hT : total L=1) :
    ∀ T∈samplingReducedLawRoots ed y n B e₀ N L,
      total T=1 ∧ ∀ p∈T,denominatorGrid (2^(k+B*N)) p.1∧0≤p.1∧p.1≤1 := by
  induction N generalizing L k with
  | zero =>
    intro T h
    have H : T=L := by simpa [samplingReducedLawRoots] using h
    subst T
    exact ⟨hT,fun p hp=>⟨by simpa using denominatorGrid_dyadic (hD p hp),hL p hp⟩⟩
  | succ N ih =>
    have hFirst : ∀ p∈L,denominatorGrid (2^(k+B*(N+1))) p.1∧0≤p.1∧p.1≤1 :=
      fun p hp=>⟨denominatorGrid_multiple (pow_dvd_pow 2 (Nat.le_add_right _ _))
        (denominatorGrid_dyadic (hD p hp)),hL p hp⟩
    intro T ht
    cases h : samplingDeterministicUpdate ed y L n B e₀ with
    | none =>
      have H : T=L := by simpa [samplingReducedLawRoots,h] using ht
      subst T
      exact ⟨hT,hFirst⟩
    | some mi =>
      obtain ⟨m,i⟩ := mi
      let R := mixLaw m ((1/2:ℚ)^i) L
      have H : T=L ∨ T∈samplingReducedLawRoots ed y n B e₀ N R := by
        simpa only [samplingReducedLawRoots,h,List.mem_cons] using ht
      rcases H with rfl|H
      · exact ⟨hT,hFirst⟩
      have hB := update_index_bound ed y L n B e₀ m i h
      have hR : total R=1 := by
        unfold R
        rw [total_mixLaw,hT,mul_one]
        ring
      obtain ⟨hT',hL'⟩ := ih (k+i) R (mixLaw_dyadic m k i L hD)
        (sampling_actual_mix_unit m _ L (sampling_dyadic_ratio_unit i) hL) hR T H
      refine ⟨hT',fun p hp=>⟨denominatorGrid_multiple (pow_dvd_pow 2 ?_) (hL' p hp).1,(hL' p hp).2⟩⟩
      rw [Nat.mul_succ]
      omega

theorem sampling_deterministic_actual_deficit_width (ed : E→Finset V) (y : E→ℚ)
    (n B N k G : ℕ) (hn : 2≤n) (e₀ : E) (L : List (SamplingAtom E))
    (hD : ∀ p∈L,dyadic k p.1) (hL : ∀ p∈L,0≤p.1∧p.1≤1) (hT : total L=1)
    (hy : ∀ e,denominatorGrid G (y e)∧0≤y e∧y e≤1) :
    let γ := samplingGammaRat n
    let D := 2^(k+B*N)*(G*γ.den)
    ∀ T∈samplingReducedLawRoots ed y n B e₀ N L, ∀ e,
      ∀ z∈samplingDeficitAmounts y T γ e,denominatorGrid D z∧-1≤z∧z≤2 := by
  intro γ D T hT' e
  obtain ⟨hMass,hGrid⟩ := sampling_deterministic_roots_raw_grid ed y n B N k e₀ L hD hL hT T hT'
  have hTD (p : SamplingAtom E) (hp : p∈T) : denominatorGrid D p.1∧0≤p.1 :=
    ⟨denominatorGrid_multiple (Nat.dvd_mul_right _ _) (hGrid p hp).1,(hGrid p hp).2.1⟩
  have hYD : denominatorGrid D (y e) :=
    denominatorGrid_multiple ((Nat.dvd_mul_right G γ.den).trans (Nat.dvd_mul_left _ _)) (hy e).1
  have hγ : denominatorGrid D γ :=
    denominatorGrid_multiple ((Nat.dvd_mul_left γ.den G).trans (Nat.dvd_mul_left _ _)) (sampling_grid_rat_den γ)
  have hγR := (sampling_rational_update_parameter_bounds n hn).1
  exact sampling_deficit_amounts_width D y T γ e hTD hMass.le ⟨hYD,(hy e).2⟩ ⟨hγ,hγR.1.le,hγR.2⟩

#print axioms sampling_deterministic_actual_series_width
#print axioms sampling_deterministic_actual_deficit_width
end FKS
