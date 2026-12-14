import Suite.PPTV23SourceScalarTangent

namespace LeanSuite.PPTSlot
open scoped BigOperators
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I]

def totalUniformizedRate (q : I→I→ℝ) (c : ℝ) (i j : I) : ℝ :=
  q i j/c+(if i=j then 1-sourceExitRate q i/c else 0)

def totalContinuousMass (q : I→I→ℝ) (c t : ℝ) (i j : I) : ℝ :=
  ∑' p,poissonWeight (c*t) p*pathMass (totalUniformizedRate q c) p i j

theorem pathMass_scaled (a : I→I→ℝ) (z : ℝ) (p : ℕ) (i j : I) :
    pathMass (fun i j => z*a i j) p i j=z^p*pathMass a p i j := by
  induction p generalizing j with
  | zero => simp [pathMass]
  | succ p ih =>
    simp only [pathMass,ih,pow_succ,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    ring

theorem totalUniformized_rows (q : I→I→ℝ) (c : ℝ) (i : I) :
    ∑ j,totalUniformizedRate q c i j=1 := by
  unfold totalUniformizedRate
  rw [Finset.sum_add_distrib,Finset.sum_ite_eq,if_pos (Finset.mem_univ _),←Finset.sum_div]
  simp [sourceExitRate]

theorem totalUniformized_nonneg (q : I→I→ℝ) (c : ℝ) (hc : 0<c)
    (hq : ∀ i j,0≤q i j) (hu : ∀ i,sourceExitRate q i≤c) (i j : I) :
    0≤totalUniformizedRate q c i j := by
  unfold totalUniformizedRate
  apply add_nonneg (div_nonneg (hq i j) hc.le)
  split
  · exact sub_nonneg.mpr ((div_le_one hc).mpr (hu i))
  · exact le_rfl

theorem totalContinuousMass_summable (q : I→I→ℝ) (c t : ℝ) (hc : 0<c) (ht : 0≤t)
    (hq : ∀ i j,0≤q i j) (hu : ∀ i,sourceExitRate q i≤c) (i j : I) :
    Summable (fun p => poissonWeight (c*t) p*pathMass (totalUniformizedRate q c) p i j) := by
  let a := totalUniformizedRate q c
  have ap := totalUniformized_nonneg q c hc hq hu
  apply Summable.of_nonneg_of_le _ _ (poissonWeight_summable (c*t))
  · intro p
    exact mul_nonneg (poissonWeight_nonneg _ (mul_nonneg hc.le ht) _) 
      (resetPathMass_nonneg a (fun _ _ => 0) ap (by simp) p i j).1
  · intro p
    apply mul_le_of_le_one_right (poissonWeight_nonneg _ (mul_nonneg hc.le ht) _)
    simpa only [one_pow] using pathMass_entry_bounded a 1 ap
      (fun i => (totalUniformized_rows q c i).le) (by norm_num) p i j

theorem scaled_poisson_pathMass (q : I→I→ℝ) (c t : ℝ) (hc : 0<c) (p : ℕ) (i j : I) :
    poissonWeight (c*t) p*pathMass (totalUniformizedRate q c) p i j =
      Real.exp (-(c*t))*(t^p/(p.factorial:ℝ))*pathMass (fun i j => c*totalUniformizedRate q c i j) p i j := by
  rw [pathMass_scaled]
  unfold poissonWeight
  rw [mul_pow]
  ring

variable {n leaves : ℕ}
local notation "W" => sourceWalkVertex n leaves
local notation "B₀" => (sourceSiteReturnKernel (n:=n) (leaves:=leaves))
local notation "B₁" => (sourceRarePathKernel (n:=n) (leaves:=leaves))

theorem source_poisson_unnormalized_term (δ μ ν c t : ℝ)
    (hc : 0<c) (eq : c=2*δ+(leaves:ℝ)*μ) (p : ℕ) (i j : W) :
    let q : W→W→ℝ := sourceWalkRate δ μ ν
    poissonWeight (c*t) p*pathMass (totalUniformizedRate q c) p i j =
      Real.exp (-(c*t))*(t^p/(p.factorial:ℝ))*pathMass (fun i j => B₀ μ i j+δ*B₁ i j) p i j := by
  dsimp only
  rw [scaled_poisson_pathMass _ c t hc p i j]
  congr 2
  funext u v
  unfold totalUniformizedRate
  rw [←uniformized_rate_partition (sourceWalkRate δ μ ν) sourceWalkIsReset]
  exact sourceWalk_unnormalized_split δ μ ν c hc.ne' eq u v

#print axioms source_poisson_unnormalized_term
end
end LeanSuite.PPTSlot
