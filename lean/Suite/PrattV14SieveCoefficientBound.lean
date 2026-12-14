import Suite.PrattV14SieveConductors
import Mathlib.Analysis.SpecialFunctions.Log.Basic

namespace Pratt
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 650000

theorem finite_harmonic_upper (N : ℕ) :
    (∑ t∈Finset.range (N+1), ((t+1:ℕ):ℝ)⁻¹) ≤ 1 + Real.log (N+1:ℕ) := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have ha : 0 < (n+1:ℕ) := Nat.succ_pos n
    have hb : 0 < (n+1+1:ℕ) := Nat.succ_pos _
    have ha' : (0:ℝ) < ((n+1:ℕ):ℝ) := by exact_mod_cast ha
    have hb' : (0:ℝ) < ((n+1+1:ℕ):ℝ) := by exact_mod_cast hb
    have HH := Real.log_le_sub_one_of_pos (div_pos ha' hb')
    rw [Real.log_div ha'.ne' hb'.ne'] at HH
    have HE : ((n+1:ℕ):ℝ) / ((n+1+1:ℕ):ℝ) - 1 = -(((n+1+1:ℕ):ℝ)⁻¹) := by
      field_simp [hb'.ne']
    rw [HE] at HH
    push_cast at *
    linarith

/-- Explicit finite (1 + log(Z/r))/r conductor coefficient bound from
    denominator uniqueness and support alone. No prime asymptotic is used. -/
theorem sieveConductorCoefficient_harmonic {I : Type*} [Fintype I] [DecidableEq I]
    {B : I→Finset ℕ} {K : I→ℕ} (hP : ∀ i p,p∈B i→p.Prime)
    (hB : ∀ i j, i≠j → Disjoint (B i) (B j))
    (Z r : ℕ) (hr : 0<r)
    (hZ : ∀ u : UpperSieveChoices B K, upperSieveDenominator u≤Z)
    (hR : r≤Z) :
    ‖sieveConductorCoefficient (B:=B) (K:=K) r‖ ≤
      (r:ℝ)⁻¹ * (1+Real.log (Z/r:ℕ)) := by
  classical
  let U := (Finset.univ : Finset (UpperSieveChoices B K)).filter
    (fun u=>r∣upperSieveDenominator u)
  let f (u : UpperSieveChoices B K) := upperSieveDenominator u/r-1
  have hp (u : UpperSieveChoices B K) : 0 < upperSieveDenominator u :=
    Nat.pos_of_ne_zero (upperSieveDenominator_squarefree hP u).ne_zero
  have hprod (u : UpperSieveChoices B K) (hu : u∈U) :
      (f u+1)*r=upperSieveDenominator u := by
    have hd := (Finset.mem_filter.mp hu).2
    have h := Nat.div_mul_cancel hd
    have hpos : 0<upperSieveDenominator u/r := Nat.div_pos (Nat.le_of_dvd (hp u) hd) hr
    dsimp [f]
    rw [Nat.sub_add_cancel hpos,h]
  have hinj : Set.InjOn f (↑U : Set (UpperSieveChoices B K)) := by
    intro u hu v hv he
    apply upperSieveDenominator_inj hP hB
    rw [← hprod u hu,← hprod v hv,he]
  have hsub : U.image f ⊆ Finset.range (Z/r) := by
    intro t ht
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp ht
    apply Finset.mem_range.mpr
    have H := Nat.div_le_div_right (c:=r) (hZ u)
    have hd := (Finset.mem_filter.mp hu).2
    have hpos : 0<upperSieveDenominator u/r := Nat.div_pos (Nat.le_of_dvd (hp u) hd) hr
    dsimp [f]
    omega
  have hdiv : 0<Z/r := Nat.div_pos hR hr
  have hsum :
      (∑ u∈U,(upperSieveDenominator u:ℝ)⁻¹) =
        (r:ℝ)⁻¹ * ∑ t∈U.image f, ((t+1:ℕ):ℝ)⁻¹ := by
    rw [Finset.mul_sum,Finset.sum_image]
    · apply Finset.sum_congr rfl
      intro u hu
      rw [← hprod u hu,Nat.cast_mul]
      have hf : (((f u+1:ℕ):ℝ)) ≠ 0 := by positivity
      have hrr : (r:ℝ) ≠ 0 := by exact_mod_cast hr.ne'
      field_simp [hf,hrr]
      ring
    · exact hinj
  have hb := finite_harmonic_upper (Z/r-1)
  rw [Nat.sub_add_cancel hdiv] at hb
  calc
    _ ≤ ∑ u, if r∣upperSieveDenominator u then (upperSieveDenominator u:ℝ)⁻¹ else 0 :=
      sieveConductorCoefficient_norm hP r
    _ = (r:ℝ)⁻¹ * ∑ t∈U.image f, ((t+1:ℕ):ℝ)⁻¹ := by
      rw [← hsum,Finset.sum_filter]
    _ ≤ (r:ℝ)⁻¹ * (1+Real.log (Z/r:ℕ)) :=
      mul_le_mul_of_nonneg_left ((Finset.sum_le_sum_of_subset_of_nonneg hsub
        (fun t ht hnot=>by positivity)).trans hb) (by positivity)

#print axioms finite_harmonic_upper
#print axioms sieveConductorCoefficient_harmonic
end
end Pratt
