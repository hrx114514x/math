import Suite.RankV10EndpointActualTraceBudget
import Suite.RankV10SaturatedSkewEndpointTraceCommonAxis
namespace PPTRank
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 4200000
/-- The source no-skew trace conclusion with actual group projection
operators, both actual endpoint orthogonality budgets, and the literal
mixed wedge trace. No numerical trace upper bounds are assumed. -/
theorem actual_orthogonal_endpoint_group_budgets_force_shared_axis
    {E K Q P : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [Fintype K] [Fintype Q] [Fintype P] [Nonempty Q]
    (L : K → Submodule ℂ E) (U V : Submodule ℂ E)
    (hu : 0<Module.finrank ℂ U) (hv : 1<Module.finrank ℂ V)
    (q : K → Q) (p : K → P) (qin : Function.Surjective q) (pin : Function.Surjective p)
    (hinj : Function.Injective (fun k => (q k,p k)))
    (A : Q → Submodule ℂ E) (B : P → Submodule ℂ E)
    (hOA : ∀ i j, i≠j → ∀ x∈A i, ∀ y∈A j, ⟪x,y⟫_ℂ=0)
    (hOB : ∀ i j, i≠j → ∀ x∈B i, ∀ y∈B j, ⟪x,y⟫_ℂ=0)
    (a : ∀ k, A (q k)) (b : ∀ k, B (p k))
    (ha : ∀ k, (a k:E)∈L k) (ha1 : ∀ k, ‖a k‖=1) (hb1 : ∀ k, ‖b k‖=1)
    (hPa : ∀ k,U.orthogonalProjection (a k:E)≠0)
    (hPb : ∀ k,V.orthogonalProjection (b k:E)≠0)
    (hTrace : (∑ k,‖U.orthogonalProjection (a k:E)‖^2*‖V.orthogonalProjection (b k:E)‖^2)
      =((Module.finrank ℂ U:ℝ)*(Module.finrank ℂ V:ℝ))) :
    ∃ k l, k≠l ∧ ∃ x∈L k, x∈L l ∧ x≠0 := by
  classical
  let α (g : Q) : ℝ := ∑ i, ‖U.orthogonalProjection ((stdOrthonormalBasis ℂ (A g) i : A g):E)‖^2
  let β (g : P) : ℝ := ∑ i, ‖V.orthogonalProjection ((stdOrthonormalBasis ℂ (B g) i : B g):E)‖^2
  let u (k : K) := ‖U.orthogonalProjection (a k:E)‖^2
  let v (k : K) := ‖V.orthogonalProjection (b k:E)‖^2
  have uLe (k : K) : u k≤α (q k) := actual_unit_image_square_le_basis_trace
    (U.orthogonalProjection.comp (A (q k)).subtypeL) _ _ (ha1 k)
  have vLe (k : K) : v k≤β (p k) := actual_unit_image_square_le_basis_trace
    (V.orthogonalProjection.comp (B (p k)).subtypeL) _ _ (hb1 k)
  have hα (g : Q) : 0<α g := by
    obtain ⟨k,rfl⟩ := qin g
    exact (pow_pos (norm_pos_iff.mpr (hPa k)) _).trans_le (uLe k)
  have hβ (g : P) : 0<β g := by
    obtain ⟨k,rfl⟩ := pin g
    exact (pow_pos (norm_pos_iff.mpr (hPb k)) _).trans_le (vLe k)
  have hAU : (∑ g, α g)≤(Module.finrank ℂ U:ℝ) :=
    orthogonal_endpoint_groups_total_projection_trace_le_finrank A U hOA _
  have hBV : (∑ g, β g)≤(Module.finrank ℂ V:ℝ) :=
    orthogonal_endpoint_groups_total_projection_trace_le_finrank B V hOB _
  have hBV0 : 0≤∑ g, β g := Finset.sum_nonneg fun g _ => (hβ g).le
  have hLeft : (∑ k,u k*v k)≤(∑ g,α g)*(∑ g,β g) := by
    calc
      _ ≤ ∑ k,α (q k)*β (p k) := Finset.sum_le_sum
        fun k _ => mul_le_mul (uLe k) (vLe k) (sq_nonneg _) (hα _).le
      _ ≤ ∑ z : Q×P, α z.1*β z.2 := by
        let H (z : Q×P) := α z.1*β z.2
        let f (k : K) := (q k,p k)
        change (∑ k,H (f k))≤∑ z,H z
        rw [←Finset.sum_image (fun i _ j _ hh => hinj hh)]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun z _ _ => mul_nonneg (hα _).le (hβ _).le)
      _ = _ := by
        rw [Fintype.sum_prod_type]
        simp_rw [←Finset.mul_sum,←Finset.sum_mul]
  have hRight : (∑ g,α g)*(∑ g,β g)≤(∑ k,u k*v k) := by
    change _ ≤ ∑ k,‖U.orthogonalProjection (a k:E)‖^2*‖V.orthogonalProjection (b k:E)‖^2
    rw [hTrace]
    exact mul_le_mul hAU hBV hBV0 (by positivity)
  have hEq := hLeft.antisymm hRight
  have hSumB : (∑ g,β g)=(Module.finrank ℂ V:ℝ) := by
    apply le_antisymm hBV
    exact Classical.byContradiction (fun H =>
      have hbLt := lt_of_not_ge H
      have huPos : (0:ℝ)<Module.finrank ℂ U := by exact_mod_cast hu
      have HH := (mul_le_mul_of_nonneg_right hAU hBV0).trans_lt (mul_lt_mul_of_pos_left hbLt huPos)
      have hExact : (∑ g,α g)*(∑ g,β g)=(Module.finrank ℂ U:ℝ)*(Module.finrank ℂ V:ℝ) := hEq.symm.trans hTrace
      absurd HH (not_lt_of_ge hExact.ge))
  have hEqAt := (endpoint_rectangle_trace_saturation q p hinj α β u v hα hβ
    (fun _ => sq_nonneg _) (fun _ => sq_nonneg _) uLe vLe hEq).2
  have hβOne (g : P) : β g≤1 := by
    obtain ⟨k,rfl⟩ := pin g
    rw [←(hEqAt k).2]
    have H := (V.orthogonalProjection.le_opNorm (b k:E)).trans
      (mul_le_mul_of_nonneg_right V.orthogonalProjection_norm_le (norm_nonneg _))
    change ‖V.orthogonalProjection (b k:E)‖≤1*‖b k‖ at H
    rw [hb1,mul_one] at H
    change ‖(V.orthogonalProjection (b k:E):E)‖≤1 at H
    change ‖(V.orthogonalProjection (b k:E):E)‖^2≤1
    exact (pow_le_pow_left₀ (norm_nonneg _) H 2).trans_eq (one_pow _)
  apply saturated_skew_endpoint_trace_forces_common_gram_axis L U q p hinj A
    (fun g => stdOrthonormalBasis ℂ (A g)) a ha ha1 α β v hα hβ hβOne _ (fun _ => rfl)
    (fun _ => sq_nonneg _) vLe uLe hEq
  rw [hSumB]
  exact_mod_cast hv
#print axioms actual_orthogonal_endpoint_group_budgets_force_shared_axis
end PPTRank
