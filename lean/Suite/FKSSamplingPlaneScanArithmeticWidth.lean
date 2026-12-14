import Suite.FKSSamplingPlaneScanCharge
import Suite.FKSSamplingGaussianForwardBits

namespace FKS
open LeanSuite.SamplingThinning
open scoped BigOperators
variable {E : Type} [LinearOrder E] [Fintype E]

theorem sampling_box_of_grid_abs_bound (D R : ℕ) (q : ℚ) (hD : 0<D)
    (h : denominatorGrid D q) (hR : |q|≤(R:ℚ)) :
    samplingRationalBitsBox ((D*max 1 R:ℕ):ℤ) q := by
  obtain ⟨a,ha⟩ := h
  have hDQ : (0:ℚ)<D := by exact_mod_cast hD
  have HR : q=(a:ℚ)/(D:ℚ) := (eq_div_iff hDQ.ne').mpr ha
  have HA : |a|≤(D*R:ℕ) := by
    rw [HR,abs_div,abs_of_nonneg hDQ.le] at hR
    have H := (div_le_iff₀ hDQ).mp hR
    have HH : (|a|:ℚ)≤((D*R:ℕ):ℚ) := by
      push_cast
      rw [mul_comm]
      exact H
    exact_mod_cast HH
  rw [HR]
  exact sampling_rat_box_of_ratio a (D:ℤ) _ (by exact_mod_cast hD.ne')
    (HA.trans (by exact_mod_cast (Nat.mul_le_mul_left D (le_max_right 1 R))))
    (by
      rw [abs_of_nonneg (by positivity : (0:ℤ)≤D)]
      exact_mod_cast Nat.le_mul_of_pos_right D (show 0<max 1 R from lt_of_lt_of_le (by decide) (le_max_left _ _)))

/-- Actual anchor threshold, all partial q-sums used by the finite
near-plane test, its deficit and its cutoff. Works for every tested
anchor/candidate before eligibility is known. -/
theorem sampling_plane_scan_arithmetic_width (q : E→ℚ) (S : Finset E) (k n D : ℕ)
    (hk : 0<k) (hn : 0<n) (hD : 0<D) (hq : ∀ e,denominatorGrid D (q e))
    (hu : ∀ e,0≤q e∧q e≤1) :
    samplingRationalBitsBox (2*k:ℕ) (1/(2*(k:ℚ))) ∧
    (∀ T : Finset E,samplingRationalBitsBox (D*max 1 T.card:ℕ) (∑ e∈T,q e)) ∧
    samplingRationalBitsBox (D*k*max 1 (k+S.card):ℕ)
      (samplingRankFactorRat k-∑ e∈S,q e) ∧
    samplingRationalBitsBox (max (1000*n^8) (31*k^3):ℕ) (31*(k:ℚ)^3*samplingPlaneEpsRat n) := by
  have hkQ : (0:ℚ)<k := by exact_mod_cast hk
  have hnQ : (0:ℚ)<n := by exact_mod_cast hn
  have hSum0 (T : Finset E) : 0≤∑ e∈T,q e := Finset.sum_nonneg (fun e _=>(hu e).1)
  have hSum1 (T : Finset E) : (∑ e∈T,q e)≤(T.card:ℚ) := by
    simpa using (Finset.sum_le_sum (s:=T) (fun e _=>(hu e).2))
  have hSumGrid (T : Finset E) : denominatorGrid D (∑ e∈T,q e) := by
    induction T using Finset.induction_on with
    | empty => simpa using denominatorGrid_zero D
    | @insert e T he ih =>
      rw [Finset.sum_insert he]
      exact denominatorGrid_add (hq e) ih
  have hS := (sampling_plane_scan_scalar_grid q S k n D hk hn hq).1
  have hRank0 : 0≤samplingRankFactorRat k := by
    have hk1 : (1:ℚ)≤k := by exact_mod_cast hk
    unfold samplingRankFactorRat
    exact add_nonneg (sub_nonneg.mpr hk1) (div_nonneg zero_le_one hkQ.le)
  have hRank1 : samplingRankFactorRat k≤k := by
    have hk1 : (1:ℚ)≤k := by exact_mod_cast hk
    unfold samplingRankFactorRat
    have h := (div_le_one hkQ).mpr hk1
    linarith only [h]
  have hβ : |samplingRankFactorRat k-∑ e∈S,q e|≤((k+S.card:ℕ):ℚ) := by
    rw [abs_le]
    push_cast
    constructor <;> linarith only [hRank0,hRank1,hSum0 S,hSum1 S,hkQ.le]
  refine ⟨?_,fun T=>sampling_box_of_grid_abs_bound D T.card _ hD (hSumGrid T)
    (by rw [abs_of_nonneg (hSum0 T)]; exact hSum1 T),
    sampling_box_of_grid_abs_bound (D*k) (k+S.card) _ (Nat.mul_pos hD hk) hS hβ,?_⟩
  · have H : 1/(2*(k:ℚ))=((1:ℤ):ℚ)/(((2*k:ℕ):ℤ):ℚ) := by push_cast; rfl
    rw [H]
    have Hk : (0:ℤ)<((2*k:ℕ):ℤ) := by exact_mod_cast (show 0<2*k by omega)
    exact sampling_rat_box_of_ratio _ _ _ Hk.ne' (by simpa using (show (1:ℤ)≤((2*k:ℕ):ℤ) by omega))
      (by rw [abs_of_pos Hk])
  · have H : 31*(k:ℚ)^3*samplingPlaneEpsRat n=
        (((31*k^3:ℕ):ℤ):ℚ)/(((1000*n^8:ℕ):ℤ):ℚ) := by
      unfold samplingPlaneEpsRat
      push_cast
      ring
    rw [H]
    have hP : (0:ℤ)<((1000*n^8:ℕ):ℤ) := by
      exact_mod_cast Nat.mul_pos (by decide : 0<1000) (pow_pos hn 8)
    apply sampling_rat_box_of_ratio _ _ _ hP.ne'
    · rw [abs_of_nonneg (by positivity : (0:ℤ)≤((31*k^3:ℕ):ℤ))]
      exact_mod_cast le_max_right (1000*n^8) (31*k^3)
    · rw [abs_of_pos hP]
      exact_mod_cast le_max_left (1000*n^8) (31*k^3)

#print axioms sampling_plane_scan_arithmetic_width
end FKS
