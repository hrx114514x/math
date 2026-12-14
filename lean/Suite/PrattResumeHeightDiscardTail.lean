import Suite.PrattResumeHeightSourceRounding
import Mathlib.Data.Nat.Sqrt

namespace Pratt
open Filter
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 1500000

theorem pratt_discard_sqrt_negligible (D : ℝ) :
    ∀ᶠ x : ℝ in atTop, Real.sqrt x≤x/(Real.log x)^D := by
  have H := (Asymptotics.isLittleO_iff.mp
    (isLittleO_log_rpow_rpow_atTop D (by norm_num : (0:ℝ)<1/2))) (by norm_num : (0:ℝ)<1)
  filter_upwards [H,eventually_gt_atTop (1:ℝ)] with x hx hx1
  have hx0 : 0<x := by linarith
  have hp : 0<Real.log x := Real.log_pos hx1
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hp.le _),
    Real.norm_of_nonneg (Real.rpow_nonneg hx0.le _),one_mul,←Real.sqrt_eq_rpow] at hx
  apply (le_div_iff₀ (Real.rpow_pos_of_pos hp _)).mpr
  exact (mul_le_mul_of_nonneg_left hx (Real.sqrt_nonneg x)).trans_eq (Real.mul_self_sqrt hx0.le)

theorem pratt_nat_sqrt_cast_le (M : ℕ) : (Nat.sqrt M:ℝ)≤Real.sqrt (M:ℝ) := by
  have H : (Nat.sqrt M:ℝ)^2≤M := by
    exact_mod_cast (Nat.le_sqrt'.mp (le_rfl : Nat.sqrt M≤Nat.sqrt M))
  have Hr := Real.sqrt_le_sqrt H
  rwa [Real.sqrt_sq (by positivity)] at Hr

def prattFullHeightExceptions (M : ℕ) (K : ℝ) : Finset ℕ := by
  classical
  exact (Finset.Icc 17 M).filter (fun p=>p.Prime ∧ K*Real.log (Real.log (p:ℝ))*
    Real.log (Real.log (Real.log (p:ℝ)))<(height p:ℝ))

theorem pratt_full_height_count_from_truncated (M : ℕ) (C : ℝ)
    (hC : 1≤C)
    (T : ℝ) (hT : T=Real.log (Real.log (M:ℝ))) (hT4 : 4≤T) (hTL : 1≤Real.log T)
    (hAbove : ∀ p : ℕ, Nat.sqrt M < p → 17≤p → p≤M →
      1≤Real.log (Real.log (p:ℝ)) ∧ 1≤Real.log (Real.log (Real.log (p:ℝ)))) :
    ((prattFullHeightExceptions M (4*(5*(C+1)+2))).card:ℝ)≤
      Real.sqrt (M:ℝ)+(cutoffCarmichaelDeepTop (prattSourceCutoff C T) (prattSourceDepth C T) M).card := by
  classical
  let S := Finset.Icc 1 (Nat.sqrt M)
  let J := prattSourceDepth C T
  let Y := prattSourceCutoff C T
  let A := cutoffCarmichaelDeepTop Y J M
  have hJp : 0<J := by
    have H := (pratt_source_depth_bounds C T (by positivity)).1
    change C*T≤(J:ℝ) at H
    have H' : 0<C*T := by positivity
    exact_mod_cast H'.trans_le H
  have hSub : prattFullHeightExceptions M (4*(5*(C+1)+2)) ⊆ S∪A := by
    intro p hp
    obtain ⟨hI,hPrime,hbad⟩:=Finset.mem_filter.mp hp
    obtain ⟨hp17,hpM⟩:=Finset.mem_Icc.mp hI
    by_cases h : p≤Nat.sqrt M
    · exact Finset.mem_union_left _ (Finset.mem_Icc.mpr ⟨by omega,h⟩)
    · have hSQ : (M:ℝ)≤(p:ℝ)^2 := by
        exact_mod_cast ((Nat.sqrt_lt'.mp (by omega : Nat.sqrt M<p)).le)
      have hlogs := hAbove p (by omega) hp17 hpM
      have hscale := pratt_iterated_log_scale_upper_range (M:ℝ) (p:ℝ)
        (by exact_mod_cast (by omega : 1<p)) (by exact_mod_cast hpM) hSQ hlogs.1 hlogs.2
      rw [←hT] at hscale
      have hK : 0≤5*(C+1)+2 := by linarith
      have hMul := mul_le_mul_of_nonneg_left hscale hK
      have hJ : J≤cutoffHeight Y p := by
        by_contra! H
        have hh := pratt_actual_full_height_threshold C T hC hT4 hTL p hPrime H
        nlinarith only [hMul,hh,hbad]
      have hY : Y≤p := by
        by_contra! H
        rw [cutoffHeight_small H] at hJ
        omega
      exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hY,hpM⟩,hPrime,hJ⟩)
  have H : (((prattFullHeightExceptions M (4*(5*(C+1)+2))).card):ℝ)≤(S.card:ℝ)+(A.card:ℝ) := by
    exact_mod_cast (Finset.card_le_card hSub).trans (Finset.card_union_le _ _)
  have HS : (S.card:ℝ)≤Real.sqrt (M:ℝ) := by
    have HS₁ : S.card = Nat.sqrt M := by simp [S,Nat.card_Icc]
    rw [HS₁]
    exact pratt_nat_sqrt_cast_le M
  exact H.trans (add_le_add_right HS _)

#print axioms pratt_discard_sqrt_negligible
#print axioms pratt_full_height_count_from_truncated
end
end Pratt
