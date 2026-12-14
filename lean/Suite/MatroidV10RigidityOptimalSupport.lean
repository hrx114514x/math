import Suite.MatroidV10RigidityThresholdActual
import Suite.MatroidV10RyserFinish

namespace MatroidBounds
open scoped BigOperators
open Set
noncomputable section
set_option maxHeartbeats 0
variable {E V C : Type} [Fintype E] [Fintype V] [Fintype C] [DecidableEq E] [DecidableEq V] [DecidableEq C]

/-- Any genuinely near-extremal weighting of a finite intersecting partite
    family forces some extreme optimum to attain the exact bound d. -/
theorem rigidity_near_extremal_attains_exact
    (edge : E → Finset V) (col : V → C)
    (d : ℕ) (hd : 2 ≤ d) (hColors : Fintype.card C=d+1)
    (hEdge : ∀ e, (edge e).card=d+1)
    (hColor : ∀ e c, ∃! v, v ∈ edge e ∧ col v=c)
    (hInt : ∀ e g, ∃ v, v∈edge e ∧ v∈edge g)
    (x : E → ℝ) (hx : x ∈ FKS.fracSet edge)
    (hNear : (d:ℝ)-1/(2*(d:ℝ)-1) < ∑ e : E,x e) :
    ∃ z ∈ (FKS.fracSet edge).extremePoints ℝ, (∑ e : E,z e) = d := by
  classical
  have hTwo : 1 < Fintype.card C := by omega
  obtain ⟨c₀,c₁,hneq⟩ := Fintype.exists_pair_of_one_lt_card hTwo
  have hn (e : E) : (edge e).Nonempty := by
    obtain ⟨v,hv,_⟩ := hColor e c₀
    exact ⟨v,hv.1⟩
  obtain ⟨z,hz,hLarge⟩ := frac_exists_extreme_large_sum edge hn _ ⟨x,hx,hNear⟩
  refine ⟨z,hz,?_⟩
  have hBound : (∑ e : E,z e) ≤ d := by
    have h := fractional_ryser_intersecting edge col c₀ c₁ hneq (d+1) (by omega)
      hEdge hColor hInt z hz.1
    simpa using h
  apply le_antisymm hBound
  apply le_of_not_gt
  intro hW
  obtain ⟨hR,hRsum⟩ := restrict_extreme_to_positive_support edge z hz
  let X := {e : E // 0 < z e}
  let ed (e : X) := edge e.val
  let y (e : X) := z e.val
  change y ∈ (FKS.fracSet ed).extremePoints ℝ at hR
  change (∑ e : X,y e) = ∑ e : E,z e at hRsum
  have hStrong (a b : X → ℝ)
      (ha : RankFeasible (FKS.vertexRow ed) (fun _ => 1) a)
      (hb : RankFeasible (FKS.vertexRow ed) (fun _ => 1) b)
      (hmid : ∀ e, y e = (a e+b e)/2) : a=y ∧ b=y := by
    apply hR.2 ha hb
    refine ⟨(1/2:ℝ),(1/2:ℝ),by norm_num,by norm_num,by norm_num,?_⟩
    funext e
    change (1/2:ℝ)*a e+(1/2:ℝ)*b e=y e
    linarith only [hmid e]
  have hLow := rigidity_positive_extreme_gap ed col d hd hColors (fun e => hEdge e.val)
    (fun e => hColor e.val) (fun e g => hInt e.val g.val)
    y hR.1 (fun e => e.property) hStrong (by rwa [hRsum])
  rw [hRsum] at hLow
  linarith only [hLow,hLarge]

#print axioms rigidity_near_extremal_attains_exact
end
end MatroidBounds
