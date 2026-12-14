import Suite.PrattResumeActualStateModulo

namespace Pratt
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 1000000

/-- The actual modular affine prime tests and harmonic multiplier weights
    on every decoration of a concrete plane shape. The only cutoff
    restriction is that the permitted multiplier indices are ≤ N. -/
theorem pratt_actual_local_plane_weights (Y : ℕ) (F τ : ℝ)
    (hF : 1≤F) (hτ : 0≤τ) (hτ₂ : τ≤2)
    (hY : 3904*Real.log 2≤Real.log (Y:ℝ)) (hYp : 0<Y)
    (I : Finset ℕ) (N : ℕ) (hI : ∀ i∈I,i ≤ N)
    (f : PlaneForest) (q : ℕ) (hq : q.Coprime (prattCutoffModulus Y)) :
    let P := prattCutoffModulus Y
    let B (i : ℕ) := if prattScale i≤F*Real.log (Y:ℝ) then prattMultiplierIndex i else ∅
    let W := prattTransitionKernel (I.biUnion B) (fun p=>p.Coprime P)
       (fun m a=>(m*a+1)%P) (fun m=>τ/(m:ℝ))
    prattUncompressedMass (prattGoodResidues P) W f (q%P) ≤
      (prattTVConstant F)^f.nodes*((prattScale N/prattScale 0)^(1/4:ℝ))^(2*f.leaves) := by
  classical
  dsimp only
  let P := prattCutoffModulus Y
  let B (i : ℕ) := if prattScale i≤F*Real.log (Y:ℝ) then prattMultiplierIndex i else ∅
  let w (m : ℕ) := τ/(m:ℝ)
  let W := prattTransitionKernel (I.biUnion B) (fun p=>p.Coprime P) (fun m a=>(m*a+1)%P) w
  let S := prattGoodResidues P
  let D := (prattScale N/prattScale 0)^(1/4:ℝ)
  change prattUncompressedMass S W f (q%P) ≤ (prattTVConstant F)^f.nodes*D^(2*f.leaves)
  have hP : 0<P := by
    unfold P prattCutoffModulus
    apply Finset.prod_pos
    intro p hp
    exact (Finset.mem_filter.mp hp).2.pos
  have hC : 0≤prattTVConstant F := by
    have H := (pratt_local_path_rates_explicit Y F τ hY hYp hF hτ hτ₂).1
    unfold prattTVConstant
    exact mul_nonneg H.le
      (div_nonneg (by norm_num) (sub_nonneg.mpr prattDescentBase_lt_one.le))
  have hD : 1≤D := by
    have H : 1 ≤ prattScale N/prattScale 0 := by
      rw [le_div_iff₀ (prattScale_pos _),one_mul]
      unfold prattScale
      simp only [pow_zero,one_mul]
      exact le_mul_of_one_le_left (Real.log_nonneg (by norm_num)) (one_le_pow₀ (by norm_num))
    simpa [D] using Real.rpow_le_rpow (by norm_num : (0:ℝ)≤1) H (by norm_num : (0:ℝ)≤1/4)
  have hW (a b : ℕ) : 0≤W a b := Finset.sum_nonneg (fun m _=>div_nonneg hτ (by positivity))
  have hB (i : ℕ) : B i⊆prattMultiplierIndex i := by
    unfold B
    split <;> simp
  have exactMass (n a : ℕ) (ha : a∈S) :
      (∑ p∈S,prattSingleEdgePath S W n a p) =
      prattIndexSum I n (fun is=>prattPathMass B (fun p=>p.Coprime P) w is a) := by
    have ha' := Finset.mem_filter.mp ha
    have H := pratt_actual_modular_run_mass P hP (I.biUnion B) w n a ha'.2
    rw [Nat.mod_eq_of_lt (Finset.mem_range.mp ha'.1)] at H
    exact H.trans (pratt_dyadic_union_path_mass I B hB _ w n a)
  apply pratt_plane_weight_le S W _ D hC hD hW
  · intro n a ha
    rw [exactMass n a ha]
    cases n with
    | zero => simpa [prattIndexSum,prattPathMass] using hD
    | succ n =>
      exact pratt_local_TV Y F τ hF hτ hτ₂ hY hYp I I 0 N n a
        (fun i _=>Nat.zero_le i) hI (fun _=>hI) (Finset.mem_filter.mp ha).2
  · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ hP),(pratt_mod_coprime _ _).mpr hq⟩

#print axioms pratt_actual_local_plane_weights
end
end Pratt
