import Suite.FKSSamplingActualDyadicStepCapped
import Suite.FKSSamplingExecutableDyadicSearch

namespace FKS
open scoped BigOperators
set_option maxHeartbeats 2200000
set_option linter.unusedSectionVars false
noncomputable section
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]

/-- The contraction holds for the actual, deterministically computed
halving exponent, not just for an existential accepted step. -/
theorem actual_sampling_dyadic_halving_contraction (ed : E→Finset V)
    (y : E→ℚ) (L : List (SamplingAtom E)) (M : Finset E) (n : ℕ) (hn : 0<n)
    (hnE : Fintype.card E≤n) (γ κ D : ℚ) (hk : 0<κ) (hD : 0<D)
    (hb : κ*D/(n:ℚ)≤1) (Bexp : ℕ) (hExp : (1/2:ℚ)^Bexp ≤ κ*D/(n:ℚ))
    (hL : LeanSuite.SamplingThinning.admissible (Matching ed) L) (h1 : samplingListMass L=1)
    (hM : Matching ed M)
    (hMax : ∀ e, actualListDeficit y L γ e≤(D:ℝ))
    (hPrice : (κ:ℝ)*(D:ℝ)≤∑ e,actualListDeficit y L γ e*
      ((if e∈M then 1 else 0)-(samplingLawListMarginal e L:ℝ))) :
    let i := samplingHalvings (κ*D/(n:ℚ)) Bexp
    i≤Bexp ∧ let R := LeanSuite.SamplingThinning.mixLaw M ((1/2:ℚ)^i) L
      LeanSuite.SamplingThinning.admissible (Matching ed) R ∧ samplingListMass R=1 ∧
      R.length=L.length+1 ∧
      LeanSuite.SamplingProgress.normSq (actualListDeficit y R γ)≤
        (1-(κ:ℝ)^2/(2*(n:ℝ)^2))*LeanSuite.SamplingProgress.normSq (actualListDeficit y L γ) := by
  classical
  let B := κ*D/(n:ℚ)
  have hnQ : 0<(n:ℚ) := by exact_mod_cast hn
  have hnR : 0<(n:ℝ) := by exact_mod_cast hn
  let i := samplingHalvings B Bexp
  have hb₂ : B≤2 := hb.trans (by norm_num)
  obtain ⟨hi,hLower,hUpper⟩ := sampling_halvings_accepted B Bexp hb₂ hExp
  let t := (1/2:ℚ)^i
  let R := LeanSuite.SamplingThinning.mixLaw M t L
  let a (e : E) : ℝ := if e∈M then 1 else 0
  let v (e : E) : ℝ := samplingLawListMarginal e L
  let w (e : E) : ℝ := samplingLawListMarginal e R
  let Y (e : E) : ℝ := y e
  have ht : 0≤t := pow_nonneg (by norm_num) _
  have hT : t≤1 := hUpper.trans hb
  obtain ⟨hR,hMass,hCoord⟩ := LeanSuite.SamplingThinning.mixLaw_probability (Matching ed) M t L
    hM hL h1 ht hT
  have hMix : w=LeanSuite.SamplingProgress.mix v a (t:ℝ) := by
    funext e
    change (LeanSuite.SamplingThinning.marginal e (LeanSuite.SamplingThinning.mixLaw M t L):ℝ)=
      ((1-(t:ℝ))*v e+(t:ℝ)*a e)
    rw [hCoord]
    by_cases H : e∈M <;> simp [H,a,v]
  have ha (e : E) : 0≤a e ∧ a e≤1 := by
    by_cases H : e∈M <;> simp [a,H]
  have hv (e : E) : 0≤v e ∧ v e≤1 := by
    obtain ⟨HH,HC⟩ := actual_sampling_list_marginal_between_zero_one ed L hL h1 e
    change 0≤(samplingLawListMarginal e L:ℝ) ∧ (samplingLawListMarginal e L:ℝ)≤1
    exact ⟨by exact_mod_cast HH,by exact_mod_cast HC⟩
  have hnE' : (Fintype.card E:ℝ)≤n := by exact_mod_cast hnE
  have hNew := LeanSuite.SamplingProgress.update_decreases Y v a γ t κ D n hv ha
    (by exact_mod_cast ht) hnE' hPrice
  have hNorm := LeanSuite.SamplingProgress.normSq_deficit_le Y v γ D n (by exact_mod_cast hD.le) hnE' hMax
  have hLower' : (κ:ℝ)*(D:ℝ)/(2*(n:ℝ))≤(t:ℝ) := by
    have H : ((B:ℚ):ℝ)/2≤(t:ℝ) := by exact_mod_cast hLower
    dsimp [B] at H
    push_cast at H
    convert H using 1
    ring
  have hUpper' : (t:ℝ)≤(κ:ℝ)*(D:ℝ)/(n:ℝ) := by
    have H : (t:ℝ)≤(B:ℝ) := by exact_mod_cast hUpper
    simpa [B] using H
  have hC := LeanSuite.SamplingProgress.geometric_step hNorm hNew hnR (by exact_mod_cast hk.le)
    (by exact_mod_cast hD.le) (by exact_mod_cast ht) hLower' hUpper'
  rw [← hMix] at hC
  exact ⟨hi,hR,hMass,by simp [LeanSuite.SamplingThinning.mixLaw],hC⟩

#print axioms actual_sampling_dyadic_halving_contraction
end
end FKS
