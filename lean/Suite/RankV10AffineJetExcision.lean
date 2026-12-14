import Suite.RankV10AffineJetInterpolation
import Suite.RankV10LeadingIdealNakayama
import Mathlib.RingTheory.Localization.AtPrime
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.RingTheory.Localization.Submodule
import Mathlib.RingTheory.Ideal.Colon
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.Analysis.Complex.Polynomial.Basic

namespace PPTRank
open MvPolynomial
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 150000

private theorem ideal_le_of_all_maximal_localizations
    {R : Type*} [CommRing R] {I J : Ideal R}
    (h : ∀ (P : Ideal R) [P.IsMaximal],
      J.map (algebraMap R (Localization.AtPrime P)) ≤
        I.map (algebraMap R (Localization.AtPrime P))) :
    J ≤ I := by
  intro r hr
  by_contra hn
  let K : Ideal R := (I : Submodule R R).colon (Submodule.span R {r})
  have hK : K ≠ ⊤ := by
    intro he
    have he' : (1 : R) ∈ K := by simp [he]
    have hi := Ideal.mem_colon_singleton.mp he'
    exact hn (by simpa using hi)
  obtain ⟨P,hP,hKP⟩ := K.exists_le_maximal hK
  letI : P.IsMaximal := hP
  let S := Localization.AtPrime P
  have hm : algebraMap R S r ∈ I.map (algebraMap R S) :=
    h P (Ideal.mem_map_of_mem _ hr)
  obtain ⟨s,hsp,hs⟩ := (IsLocalization.algebraMap_mem_map_algebraMap_iff P.primeCompl S I r).mp hm
  exact hsp (hKP (Ideal.mem_colon_singleton.mpr hs))

/-- A polynomial ideal with a finite declared zero locus equals the
intersection of the corresponding jet powers when their first nonzero
layers span. This uses the actual maximal ideals of the polynomial ring,
not an assumption on the sum of their local multiplicities. -/
theorem affine_ideal_eq_intersection_of_spanning_jet_layers
    {σ ι : Type*} [Fintype σ] [Fintype ι]
    (I : Ideal (MvPolynomial σ ℂ)) (x : ι → σ → ℂ) (k : ι → ℕ)
    (hZ : zeroLocus I ⊆ Set.range x)
    (hI : ∀ j, I ≤ (affineJetPointIdeal (x j))^(k j))
    (hLead : ∀ j, (affineJetPointIdeal (x j))^(k j) ≤ I ⊔
      (affineJetPointIdeal (x j))^(k j+1)) :
    I = ⨅ j, (affineJetPointIdeal (x j))^(k j) := by
  classical
  let R := MvPolynomial σ ℂ
  let J : Ideal R := ⨅ j, (affineJetPointIdeal (x j))^(k j)
  show I = J
  apply le_antisymm (le_iInf hI)
  apply ideal_le_of_all_maximal_localizations
  intro P hP
  let S := Localization.AtPrime P
  let f := algebraMap R S
  by_cases hIP : I ≤ P
  · have hnonempty : (zeroLocus P).Nonempty := by
      by_contra h
      have hz : zeroLocus P = ∅ := Set.not_nonempty_iff_eq_empty.mp h
      have he := MvPolynomial.vanishingIdeal_zeroLocus_eq_radical P
      rw [hz,vanishingIdeal_empty,hP.isPrime.isRadical.radical] at he
      exact hP.ne_top he.symm
    obtain ⟨z,hz⟩ := hnonempty
    have hiz : z ∈ zeroLocus I := fun a ha => hz a (hIP ha)
    obtain ⟨j,hj⟩ := hZ hiz
    have hPj : P ≤ affineJetPointIdeal (x j) := by
      intro a ha
      change eval (x j) a = 0
      rw [hj]
      exact hz a ha
    have hProper : affineJetPointIdeal (x j) ≠ ⊤ := by
      intro ht
      have hn : (1 : R) ∈ affineJetPointIdeal (x j) := by simp [ht]
      change eval (x j) 1 = 0 at hn
      simpa using hn
    have hEq : affineJetPointIdeal (x j) = P :=
      (hP.eq_of_le hProper hPj).symm
    have hm : P.map f = IsLocalRing.maximalIdeal S := Localization.AtPrime.map_eq_maximalIdeal
    have hLow : I.map f ≤ IsLocalRing.maximalIdeal S ^ (k j) := by
      have he := Ideal.map_mono (f := f) (hI j)
      rwa [hEq,Ideal.map_pow,hm] at he
    have hMain : IsLocalRing.maximalIdeal S ^ (k j) ≤ I.map f ⊔
        IsLocalRing.maximalIdeal S ^ (k j+1) := by
      have he := Ideal.map_mono (f := f) (hLead j)
      rwa [hEq,Ideal.map_sup,Ideal.map_pow,Ideal.map_pow,hm] at he
    letI : IsNoetherianRing S := IsLocalization.isNoetherianRing P.primeCompl S inferInstance
    have hFull := local_ideal_eq_power_of_leading_forms_span (I.map f) (k j) hLow hMain
    have he := Ideal.map_mono (f := f) (iInf_le (fun i => (affineJetPointIdeal (x i))^(k i)) j)
    rwa [hEq,Ideal.map_pow,hm,← hFull] at he
  · have hex : ∃ a ∈ I, a ∉ P := by
      by_contra hn
      apply hIP
      intro a ha
      by_contra hap
      exact hn ⟨a,ha,hap⟩
    obtain ⟨a,ha,hap⟩ := hex
    have hu : IsUnit (f a) :=
      IsLocalization.map_units S (⟨a,hap⟩ : P.primeCompl)
    rw [Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem f ha) hu]
    exact le_top

#print axioms affine_ideal_eq_intersection_of_spanning_jet_layers
end PPTRank
