import Suite.MatroidV10RyserRows
import Suite.MatroidV10RyserSupport

namespace MatroidBounds
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 0
variable {E V C : Type} [Fintype E] [Fintype V] [Fintype C] [DecidableEq E] [DecidableEq V]

/-- The intersecting fractional Ryser bound for arbitrary finite weights:
    extract an extreme violation by compactness, trim its actual zero
    coordinates, then apply the incidence argument. -/
theorem fractional_ryser_intersecting
    (edge : E → Finset V) (col : V → C) (c₀ c₁ : C) (hc : c₀ ≠ c₁)
    (k : ℕ) (hk : 1 < k) (hEdge : ∀ e, (edge e).card = k)
    (hColor : ∀ (e : E) (c : C), ∃! v, v ∈ edge e ∧ col v = c)
    (hi : ∀ e f, ∃ v, v ∈ edge e ∧ v ∈ edge f)
    (x : E → ℝ) (hx : RankFeasible (FKS.vertexRow edge) (fun _ => 1) x) :
    (∑ e : E, x e) ≤ ((k-1 : ℕ):ℝ) := by
  classical
  by_contra! hbad
  have hn (e : E) : (edge e).Nonempty := by
    obtain ⟨a,ha,_⟩ := hColor e c₀
    exact ⟨a,ha.1⟩
  obtain ⟨z,hz,hzbig⟩ := frac_exists_extreme_large_sum edge hn _ ⟨x,hx,hbad⟩
  obtain ⟨hz',hzSum⟩ := restrict_extreme_to_positive_support edge z hz
  let X := {e : E // 0 < z e}
  let y : X → ℝ := fun e => z e.val
  let ed : X → Finset V := fun e => edge e.val
  change y ∈ (FKS.fracSet ed).extremePoints ℝ at hz'
  change (∑ e : X, y e) = ∑ e : E, z e at hzSum
  have hs : RankFeasible (FKS.vertexRow ed) (fun _ => 1) y := hz'.1
  have hext (f g : X → ℝ)
      (hf : RankFeasible (FKS.vertexRow ed) (fun _ => 1) f)
      (hg : RankFeasible (FKS.vertexRow ed) (fun _ => 1) g)
      (hy : ∀ e, y e = (f e+g e)/2) : f = y ∧ g = y := by
    have hh : y ∈ openSegment ℝ f g := by
      refine ⟨(1/2:ℝ),(1/2:ℝ),by norm_num,by norm_num,by norm_num,?_⟩
      funext e
      change (1/2:ℝ)*f e+(1/2:ℝ)*g e=y e
      linarith only [hy e]
    exact hz'.2 hf hg hh
  have hbound := ryser_intersecting_positive_extreme ed col c₀ c₁ hc k hk
    (fun e => hEdge e.val) (fun e => hColor e.val) (fun e f => hi e.val f.val)
    y hs (fun e => e.property) hext
  rw [hzSum] at hbound
  exact (not_lt_of_ge hbound) hzbig

#print axioms fractional_ryser_intersecting
end
end MatroidBounds
