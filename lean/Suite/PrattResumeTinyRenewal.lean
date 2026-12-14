import Suite.PrattResumeSpecialFirstSum
import Suite.PrattV14WeightedContinuation

namespace Pratt
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 900000

variable {α : Type*} [Fintype α]

/-- A compressed tiny-frontier renewal stores the exact total mass of
    all early paths A and all stopped paths with their endpoints K. -/
def frontierPathMass (A : α→ℝ) (K : α→α→ℝ) : ℕ→α→ℝ
  | 0,q => A q
  | n+1,q => A q+∑ r,K q r*frontierPathMass A K n r

/-- The manuscript's deterministic post-frontier renewal. Positive
    cutoff primes with U=log q≥16, A≤U^(1/4), and stopped mass ≤1/U
    give the exact B≤A+2U^(-1/2)≤U^(1/2) bound on every truncation. -/
theorem pratt_tiny_frontier_renewal (A : α→ℝ) (K : α→α→ℝ) (U : α→ℝ)
    (hU : ∀ q,16≤U q)
    (hA : ∀ q,A q≤Real.sqrt (Real.sqrt (U q)))
    (hK : ∀ q r,0≤K q r)
    (hRow : ∀ q, (∑ r,K q r)≤1/U q)
    (hEnd : ∀ q r,0<K q r→U r≤2*U q)
    (n : ℕ) (q : α) :
    frontierPathMass A K n q≤A q+2/Real.sqrt (U q) ∧
      frontierPathMass A K n q≤Real.sqrt (U q) := by
  have hu (q : α) : 0<U q := (by norm_num : (0:ℝ)<16).trans_le (hU q)
  have hs (q : α) : 0<Real.sqrt (U q) := Real.sqrt_pos.mpr (hu q)
  have hFinal (q : α) : A q+2/Real.sqrt (U q)≤Real.sqrt (U q) := by
    let v := Real.sqrt (U q)
    have hv2 : v^2=U q := Real.sq_sqrt (hu q).le
    have hv : 4≤v := by nlinarith [Real.sqrt_nonneg (U q),hU q]
    have hV : 0<v := hs q
    have hroot : Real.sqrt v≤v/2 := by
      apply Real.sqrt_le_iff.mpr
      constructor
      · linarith
      · have H := mul_le_mul_of_nonneg_right hv hV.le
        nlinarith
    have hInv : 2/v≤v/2 := by
      apply (div_le_iff₀ hV).mpr
      nlinarith
    have H := hA q
    change A q≤Real.sqrt v at H
    change A q+2/v≤v
    linarith only [H,hroot,hInv]
  induction n generalizing q with
  | zero =>
      have HH : A q≤A q+2/Real.sqrt (U q) := le_add_of_nonneg_right (by positivity)
      exact ⟨HH,HH.trans (hFinal q)⟩
  | succ n ih =>
      have HF :
          (∑ r,K q r*frontierPathMass A K n r)≤2/Real.sqrt (U q) := by
        calc
          _ ≤ ∑ r,K q r*(2*Real.sqrt (U q)) := by
            apply Finset.sum_le_sum
            intro r _
            by_cases H0 : K q r=0
            · simp [H0]
            · have HE := hEnd q r (lt_of_le_of_ne (hK q r) (fun E=>H0 E.symm))
              have HR : Real.sqrt (2*U q)≤2*Real.sqrt (U q) := by
                rw [Real.sqrt_mul (by norm_num)]
                exact mul_le_mul_of_nonneg_right
                  (Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩) (Real.sqrt_nonneg _)
              exact mul_le_mul_of_nonneg_left ((ih r).2.trans ((Real.sqrt_le_sqrt HE).trans HR)) (hK q r)
          _ = (∑ r,K q r)*(2*Real.sqrt (U q)) := (Finset.sum_mul _ _ _).symm
          _ ≤ (1/U q)*(2*Real.sqrt (U q)) :=
            mul_le_mul_of_nonneg_right (hRow q) (by positivity)
          _ = _ := by
            rw [←Real.sq_sqrt (hu q).le]
            field_simp [(hs q).ne'] <;> ring
      have HB : frontierPathMass A K (n+1) q≤A q+2/Real.sqrt (U q) :=
        add_le_add_left HF (A q)
      exact ⟨HB,HB.trans (hFinal q)⟩

#print axioms pratt_tiny_frontier_renewal
end
end Pratt
