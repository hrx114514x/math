import Suite.PPTV23SourceScalarTangent
import Suite.PPTV23UniformMassSymmetry

namespace LeanSuite.PPTSlot
open scoped BigOperators
noncomputable section
variable {n leaves : ℕ}
local notation "W" => sourceWalkVertex n leaves
local notation "I" => Fin (n+1)

theorem sourceSiteReturnKernel_no_move (μ : ℝ) (i j : W)
    (ne : sourceWalkSite i≠sourceWalkSite j) : sourceSiteReturnKernel μ i j=0 := by
  cases i <;> cases j <;> simp_all [sourceSiteReturnKernel,sourceWalkSite]
  intro e
  exact False.elim (ne (congrArg Prod.fst e))

theorem sourceReturn_path_site_supported (μ : ℝ) (s : ℕ) (i j : W)
    (ne : sourceWalkSite i≠sourceWalkSite j) : pathMass (sourceSiteReturnKernel μ) s i j=0 := by
  induction s generalizing j with
  | zero =>
    have h : i≠j := fun e => ne (congrArg sourceWalkSite e)
    simp [pathMass,h]
  | succ s ih =>
    rw [pathMass]
    apply Finset.sum_eq_zero
    intro k _
    by_cases h : sourceWalkSite k=sourceWalkSite j
    · have b : sourceWalkSite i≠sourceWalkSite k := fun e => ne (e.trans h)
      simp [ih k b]
    · simp [sourceSiteReturnKernel_no_move μ k j h]

theorem sourceReturn_succ_succ_local_le (μ : ℝ) (hm : 0≤μ) (hL : 0<leaves)
    (s : ℕ) (i : I) :
    pathMass (sourceSiteReturnKernel (n:=n) (leaves:=leaves) μ) (s+2) (.inl i) (.inl i)
      ≤ ((leaves:ℝ)*μ)*μ*((leaves:ℝ)*μ)^s := by
  let B : W→W→ℝ := sourceSiteReturnKernel μ
  let lam : ℝ := (leaves:ℝ)*μ
  have B0 : ∀ z w,0≤B z w := sourceSiteReturnKernel_nonneg μ hm hL
  have rows : ∀ z,∑ w,B z w≤lam := fun z => (sourceSiteReturnKernel_rows μ z).le
  have lam0 : 0≤lam := by positivity
  have unroll (j : W) :
      pathMass B (s+1) (.inl i) j = ∑ k,B (.inl i) k * pathMass B s k j := by
    simp only [pathMass_actual_matrix,pow_succ',Matrix.mul_apply,Matrix.of_apply]
  rw [pathMass]
  calc
    _ ≤ ∑ j : W, μ*pathMass B (s+1) (.inl i) j := by
      apply Finset.sum_le_sum
      intro j _
      apply mul_le_mul_of_nonneg_right _ (resetPathMass_nonneg B (fun _ _ => 0) B0 (by simp) _ _ _).1
      cases j <;> simp only [B,sourceSiteReturnKernel] <;>
        first | exact hm | split <;> simp [hm]
    _ = μ*(∑ j : W,pathMass B (s+1) (.inl i) j) := by rw [Finset.mul_sum]
    _ ≤ μ*lam^(s+1) := mul_le_mul_of_nonneg_left (pathMass_rows_bounded B lam B0 rows lam0 _ _) hm
    _ = _ := by rw [pow_succ']; ring

theorem sourceReturn_local_initial (μ : ℝ) (i : I) :
    pathMass (sourceSiteReturnKernel (n:=n) (leaves:=leaves) μ) 0 (.inl i) (.inl i)=1 ∧
    pathMass (sourceSiteReturnKernel (n:=n) (leaves:=leaves) μ) 1 (.inl i) (.inl i)=0 := by
  constructor
  · simp [pathMass]
  · simp [pathMass_actual_matrix,sourceSiteReturnKernel]

#print axioms sourceReturn_succ_succ_local_le
end
end LeanSuite.PPTSlot
