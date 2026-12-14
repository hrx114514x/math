import Suite.MatroidV10RigidityOptimalSupport
import Suite.MatroidV10RigidityExactSupportSize
import Suite.MatroidV10RigidityCoverMoments

namespace MatroidBounds
open scoped BigOperators
open Set
noncomputable section
set_option maxHeartbeats 0
variable {E V C : Type} [Fintype E] [Fintype V] [Fintype C] [DecidableEq E] [DecidableEq V] [DecidableEq C]

/-- Full local rigidity of Part III §1, stated as the concrete truncated
    projective-plane incidence package. Every allowed input edge equals
    one of the d² supported lines, including initially zero-weight edges. -/
theorem near_extremal_partite_family_is_exact_plane
    (edge : E → Finset V) (col : V → C)
    (d : ℕ) (hd : 2 ≤ d) (hColors : Fintype.card C=d+1)
    (hEdge : ∀ e, (edge e).card=d+1)
    (hColor : ∀ e c, ∃! v, v ∈ edge e ∧ col v=c)
    (hInt : ∀ e g, ∃ v, v∈edge e ∧ v∈edge g)
    (x : E → ℝ) (hx : x ∈ FKS.fracSet edge)
    (hNear : (d:ℝ)-1/(2*(d:ℝ)-1) < ∑ e : E,x e) :
    ∃ z ∈ (FKS.fracSet edge).extremePoints ℝ,
      (∑ e : E,z e)=d ∧ Fintype.card {e : E // 0 < z e}=d*d ∧
      (∀ e, 0 < z e → z e=1/(d:ℝ)) ∧
      (∀ e f, 0 < z e → 0 < z f → e≠f → ((edge e)∩(edge f)).card=1) ∧
      (∀ g, ∃ e, 0 < z e ∧ edge e=edge g) ∧
      (∀ c, (usedColorPoints (fun e : {e : E // 0 < z e} => edge e.val) col c).card=d) ∧
      (∀ a b, (∃ e, 0 < z e ∧ a∈edge e) → (∃ e, 0 < z e ∧ b∈edge e) → col a≠col b →
        ∃! e, 0 < z e ∧ a∈edge e ∧ b∈edge e) := by
  classical
  obtain ⟨z,hz,hTotal⟩ := rigidity_near_extremal_attains_exact edge col d hd hColors
    hEdge hColor hInt x hx hNear
  obtain ⟨hR,hSum⟩ := restrict_extreme_to_positive_support edge z hz
  let X := {e : E // 0 < z e}
  let ed (e : X) := edge e.val
  let y (e : X) := z e.val
  change y ∈ (FKS.fracSet ed).extremePoints ℝ at hR
  change (∑ e : X,y e)=∑ e : E,z e at hSum
  have hStrong (a b : X → ℝ)
      (ha : RankFeasible (FKS.vertexRow ed) (fun _ => 1) a)
      (hb : RankFeasible (FKS.vertexRow ed) (fun _ => 1) b)
      (hmid : ∀ e, y e = (a e+b e)/2) : a=y ∧ b=y := by
    apply hR.2 ha hb
    refine ⟨(1/2:ℝ),(1/2:ℝ),by norm_num,by norm_num,by norm_num,?_⟩
    funext e
    change (1/2:ℝ)*a e+(1/2:ℝ)*b e=y e
    linarith only [hmid e]
  have hWeight : (∑ e : X,y e)=d := hSum.trans hTotal
  have hC := rigidity_exact_support_size ed col d hd hColors (fun e => hEdge e.val)
    (fun e => hColor e.val) (fun e f => hInt e.val f.val) y hR.1 (fun e => e.property) hStrong hWeight
  obtain ⟨hUnif,hTight,hLin⟩ := rigidity_uniform_support_structure ed y d hd
    (fun e => hEdge e.val) (fun e f => hInt e.val f.val) (fun e => e.property)
    hR.1.2 hWeight hC
  obtain ⟨hDeg,hColourCount,hPair⟩ := rigidity_plane_pair_geometry ed col (fun e => hColor e.val) d hd
    y hWeight hUnif hTight hLin
  refine ⟨z,hz,hTotal,hC,fun e he => hUnif ⟨e,he⟩,?_,?_,hColourCount,?_⟩
  · intro e f he hf hne
    exact hLin ⟨e,he⟩ ⟨f,hf⟩ (fun h => hne (congrArg Subtype.val h))
  · intro g
    have hWCol : Set.InjOn col (↑(edge g) : Set V) := by
      intro a ha b hb hcol
      obtain ⟨v,hv,hUni⟩ := hColor g (col b)
      exact (hUni a ⟨ha,hcol⟩).trans (hUni b ⟨hb,rfl⟩).symm
    obtain ⟨e,he⟩ := rigidity_cover_edge_is_supported ed col d hd hC (fun e => hEdge e.val)
      (edge g) (hEdge g) hWCol (fun e => hInt g e.val) hDeg hPair
    exact ⟨e.val,e.property,he⟩
  · rintro a b ⟨e,he,ha⟩ ⟨f,hf,hb⟩ hne
    obtain ⟨w,hw,hwU⟩ := hPair a b ⟨⟨e,he⟩,ha⟩ ⟨⟨f,hf⟩,hb⟩ hne
    refine ⟨w.val,⟨w.property,hw⟩,?_⟩
    intro u hu
    exact congrArg Subtype.val (hwU ⟨u,hu.1⟩ hu.2)

#print axioms near_extremal_partite_family_is_exact_plane
end
end MatroidBounds
