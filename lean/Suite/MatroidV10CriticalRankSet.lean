import Suite.MatroidV10CriticalHull
import Suite.MatroidTraceExtremality
import Mathlib.Analysis.Convex.KreinMilman

namespace MatroidBounds
open scoped BigOperators
open Set
noncomputable section
variable {E C : Type} [Fintype E] [DecidableEq E] [Finite C]
set_option maxHeartbeats 0

def commonRankSet (r : C → Finset E → ℕ) : Set (E → ℝ) :=
  {x | (∀ e, 0 ≤ x e) ∧ ∀ c F, rankLoad x F ≤ r c F}

def commonRankIndependent (r : C → Finset E → ℕ) (F : Finset E) : Prop :=
  ∀ c, r c F = F.card

theorem commonRankSet_convex (r : C → Finset E → ℕ) : Convex ℝ (commonRankSet r) := by
  intro x hx y hy a b ha hb hab
  refine ⟨fun e => add_nonneg (mul_nonneg ha (hx.1 e)) (mul_nonneg hb (hy.1 e)),?_⟩
  intro c F
  change (∑ e ∈ F, (a*x e + b*y e)) ≤ _
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum]
  change a*rankLoad x F+b*rankLoad y F ≤ _
  have h := add_le_add (mul_le_mul_of_nonneg_left (hx.2 c F) ha)
    (mul_le_mul_of_nonneg_left (hy.2 c F) hb)
  rw [← add_mul,hab,one_mul] at h
  exact h

theorem commonRankSet_compact [Nonempty C] (r : C → Finset E → ℕ)
    (hcard : ∀ c F, r c F ≤ F.card) : IsCompact (commonRankSet r) := by
  classical
  let Y : Set (E → ℝ) := Set.pi Set.univ (fun _ : E => Set.Icc (0:ℝ) 1)
  let R : Set (E → ℝ) := ⋂ c : C, ⋂ F : Finset E, {y | rankLoad y F ≤ (r c F : ℝ)}
  have hY : IsCompact Y := isCompact_univ_pi (fun _ => isCompact_Icc)
  have hR : IsClosed R := isClosed_iInter fun c => isClosed_iInter fun F =>
    isClosed_le (continuous_finset_sum _ fun e _ => continuous_apply e) continuous_const
  suffices hEq : commonRankSet r = Y ∩ R by rw [hEq]; exact hY.inter_right hR
  ext x
  constructor
  · intro hx
    refine ⟨?_,?_⟩
    · intro e _
      let c : C := Classical.choice inferInstance
      have h := hx.2 c {e}
      have hh : (r c {e} : ℝ) ≤ 1 := by exact_mod_cast (show r c {e} ≤ 1 by simpa using hcard c {e})
      exact ⟨hx.1 e,(show x e ≤ r c {e} by simpa [rankLoad] using h).trans hh⟩
    · exact Set.mem_iInter.mpr (fun c => Set.mem_iInter.mpr (hx.2 c))
  · intro hx
    exact ⟨fun e => (hx.1 e (Set.mem_univ e)).1,fun c F => Set.mem_iInter.mp (Set.mem_iInter.mp hx.2 c) F⟩

theorem commonRankSet_extreme_failure [Nonempty C] (r : C → Finset E → ℕ)
    (hcard : ∀ c F, r c F ≤ F.card) (β : ℝ)
    (hf : ∃ x ∈ commonRankSet r, (fun e => x e/β) ∉ Critical.LawHull (commonRankIndependent r)) :
    ∃ x ∈ (commonRankSet r).extremePoints ℝ, (fun e => x e/β) ∉ Critical.LawHull (commonRankIndependent r) := by
  classical
  by_contra! h
  obtain ⟨x,hx,hxx⟩ := hf
  let D : (E → ℝ) →ₗ[ℝ] (E → ℝ) := (1/β : ℝ) • LinearMap.id
  have hD (x : E → ℝ) : D x = fun e => x e/β := by ext e; simp [D,div_eq_mul_inv,mul_comm]
  let A : Set (E → ℝ) := (fun x : E → ℝ => D x) ⁻¹' Critical.LawHull (commonRankIndependent r)
  have hc : Convex ℝ A := (Critical.lawHull_convex _).linear_preimage D
  have hDcont : Continuous (fun x : E → ℝ => fun e : E => x e/β) :=
    continuous_pi (fun e : E => (show Continuous (fun f : E → ℝ => f e) from continuous_apply e).div_const β)
  have hDcont' : Continuous (fun x : E → ℝ => D x) := by
    simpa only [hD] using hDcont
  have hclose : IsClosed A := (Critical.lawHull_compact _).isClosed.preimage hDcont' 
  have hstart : (commonRankSet r).extremePoints ℝ ⊆ A := by
    intro y hy
    change D y ∈ Critical.LawHull (commonRankIndependent r)
    rw [hD]
    exact h y hy
  have hC := closure_minimal (convexHull_min hstart hc) hclose
  rw [closure_convexHull_extremePoints (commonRankSet_compact r hcard) (commonRankSet_convex r)] at hC
  have hh := hC hx
  change D x ∈ Critical.LawHull (commonRankIndependent r) at hh
  rw [hD] at hh
  exact hxx hh

#print axioms commonRankSet_compact
#print axioms commonRankSet_extreme_failure
end
end MatroidBounds
