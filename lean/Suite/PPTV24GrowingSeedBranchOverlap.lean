import Mathlib.Topology.Basic
import Mathlib.Analysis.Complex.Basic
namespace LeanSuite.PPTSlot
open Filter Set
open scoped Topology
noncomputable section
variable {I P E : Type} [TopologicalSpace I] [TopologicalSpace P] [TopologicalSpace E]
theorem seed_unique_local_branches_overlap
    (p : I→P) (b : I→E) (pc : Continuous p) (bc : Continuous b)
    (rel : P→E→Prop) (actual : ∀ t, rel (p t) (b t)) (G : I→P→E)
    (atBase : ∀ t,G t (p t)=b t)
    (cont : ∀ t,ContinuousAt (G t) (p t))
    (valid : ∀ t,∀ᶠ q in 𝓝 (p t), rel q (G t q))
    (unique : ∀ t, ∀ᶠ x in 𝓝 (p t,b t), rel x.1 x.2 → G t x.1=x.2) :
    ∀ t,∀ᶠ s in 𝓝 t, G s =ᶠ[𝓝 (p s)] G t := by
  intro t
  let T : Set (P × E) := {x|rel x.1 x.2 → G t x.1=x.2}
  obtain ⟨V,VT,vO,vM⟩ := mem_nhds_iff.mp (unique t : T∈𝓝 (p t,b t))
  have pb : Continuous (fun t : I => (p t,b t)) := pc.prodMk bc
  have ve : ∀ᶠ s in 𝓝 t, (p s,b s)∈V := pb.continuousAt.eventually (vO.mem_nhds vM)
  filter_upwards [ve] with s vs
  have c : ContinuousAt (fun q => (q,G s q)) (p s) := continuous_id.continuousAt.prodMk (cont s)
  have tm : V∈𝓝 ((fun q => (q,G s q)) (p s)) := by
    simpa only [atBase s] using vO.mem_nhds vs
  filter_upwards [c.eventually tm,valid s] with q qV qA
  exact (VT qV qA).symm
#print axioms seed_unique_local_branches_overlap
end
end LeanSuite.PPTSlot
