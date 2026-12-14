import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic

namespace FranklScalarBranch
open Real

/-- Exact local coefficient optimization from Lemma 2: on a region with
one affine envelope and a fixed price branch, a non-endpoint coefficient
cannot beat both endpoints. The optional negative log branch is handled
by a second explicit Jensen comparison. -/
theorem branch_endpoints (A B U W l r a b : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b=1) (hW : 0 ≤ W)
    (hl : 0 < A+B*l) (hr : 0 < A+B*r)
    (hl' : 0 < 1-l) (hr' : 0 < 1-r) :
    let c := a*l+b*r
    U*c-W*log (1-c)-log (A+B*c) ≤
      max (U*l-W*log (1-l)-log (A+B*l))
        (U*r-W*log (1-r)-log (A+B*r)) := by
  dsimp only
  let c := a*l+b*r
  have h₁ := strictConcaveOn_log_Ioi.concaveOn.2
    (show 1-l ∈ Set.Ioi (0:ℝ) from hl')
    (show 1-r ∈ Set.Ioi (0:ℝ) from hr') ha hb hab
  have h₂ := strictConcaveOn_log_Ioi.concaveOn.2
    (show A+B*l ∈ Set.Ioi (0:ℝ) from hl)
    (show A+B*r ∈ Set.Ioi (0:ℝ) from hr) ha hb hab
  simp only [smul_eq_mul] at h₁ h₂
  have hc₁ : a*(1-l)+b*(1-r)=1-c := by dsimp [c]; linarith
  have hc₂ : a*(A+B*l)+b*(A+B*r)=A+B*c := by
    dsimp [c]
    rw [show b=1-a by linarith]
    ring
  rw [hc₁] at h₁
  rw [hc₂] at h₂
  have h₃ := mul_le_mul_of_nonneg_left h₁ hW
  let L := U*l-W*log (1-l)-log (A+B*l)
  let R := U*r-W*log (1-r)-log (A+B*r)
  change U*c-W*log (1-c)-log (A+B*c) ≤ max L R
  calc
    _ ≤ a*L+b*R := by dsimp [L,R,c]; linarith
    _ ≤ a*max L R + b*max L R := add_le_add
      (mul_le_mul_of_nonneg_left (le_max_left _ _) ha)
      (mul_le_mul_of_nonneg_left (le_max_right _ _) hb)
    _ = max L R := by rw [← add_mul,hab,one_mul]

/-- The branch without the logarithmic coefficient, including the endpoint
c=1 where the scalar price convention explicitly keeps the linear term. -/
theorem linear_branch_endpoints (A B U l r a b : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b=1)
    (hl : 0 < A+B*l) (hr : 0 < A+B*r) :
    let c := a*l+b*r
    U*c-log (A+B*c) ≤ max (U*l-log (A+B*l)) (U*r-log (A+B*r)) := by
  dsimp only
  let c := a*l+b*r
  have h := strictConcaveOn_log_Ioi.concaveOn.2
    (show A+B*l ∈ Set.Ioi (0:ℝ) from hl)
    (show A+B*r ∈ Set.Ioi (0:ℝ) from hr) ha hb hab
  simp only [smul_eq_mul] at h
  have hc : a*(A+B*l)+b*(A+B*r)=A+B*c := by
    dsimp [c]
    rw [show b=1-a by linarith]
    ring
  rw [hc] at h
  let L := U*l-log (A+B*l)
  let R := U*r-log (A+B*r)
  change U*c-log (A+B*c) ≤ max L R
  calc
    _ ≤ a*L+b*R := by dsimp [L,R,c]; linarith
    _ ≤ a*max L R+b*max L R := add_le_add
      (mul_le_mul_of_nonneg_left (le_max_left _ _) ha)
      (mul_le_mul_of_nonneg_left (le_max_right _ _) hb)
    _ = max L R := by rw [← add_mul,hab,one_mul]

end FranklScalarBranch

#print axioms FranklScalarBranch.branch_endpoints
#print axioms FranklScalarBranch.linear_branch_endpoints
