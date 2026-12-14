import Suite.FKSEqualityBoundaryPlane
import Suite.MatroidV10RyserSupport

namespace FKS
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 750000
set_option linter.unusedSectionVars false
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]

/-- A uniform intersecting family with distinct edges and a feasible
    fractional sum > k−1 is itself a genuine projective plane.
    The input x need not be optimal or have equal entries. The geometric
    optimizer is extracted from an actual basic sub-support. -/
theorem uniform_large_clique_is_plane (ed : E → Finset V) (x : E → ℝ) (k : ℕ)
    (hk : 2≤k) (hK : ∀ e,(ed e).card=k) (hC : ∀ e f,(ed e∩ed f).Nonempty)
    (hinj : Function.Injective ed) (hx : Feasible ed x)
    (hM : (k:ℝ)-1<∑ e,x e) :
    ∃ P : SupportedPlane ed (fun _ => 1/(k:ℝ)), P.k=k := by
  classical
  have he (e : E) : (ed e).Nonempty := Finset.card_pos.mp (by rw [hK]; omega)
  obtain ⟨z,hz,hZ⟩ := MatroidBounds.frac_exists_extreme_large_sum ed he _ ⟨x,hx,hM⟩
  obtain ⟨hr,hsum⟩ := MatroidBounds.restrict_extreme_to_positive_support ed z hz
  let Z := {e : E // 0<z e}
  let edges (e : Z) : Finset V := ed e.val
  let xZ (e : Z) : ℝ := z e.val
  change xZ∈(fracSet edges).extremePoints ℝ at hr
  change (∑ e : Z,xZ e)=∑ e,z e at hsum
  obtain ⟨_,hN,_,hI,hD,hU⟩ := basic_uniform_has_projective_incidence
    edges xZ k hk (fun e => hK e.val) (fun e f => hC e.val f.val)
    hr (fun e => e.property) (hsum ▸ hZ)
  have hp (e : E) : 0<z e := by
    obtain ⟨f,hf⟩ := projective_k_hit_set_is_line edges k hk (fun e => hK e.val)
      hN hI (fun v hv => (hD v hv).1) hU (ed e) (hK e).le (fun f => hC e f.val)
    exact hinj hf ▸ f.property
  obtain ⟨hEq,hN,hV,hI,hT,hU⟩ :=
    basic_uniform_has_projective_incidence ed z k hk hK hC hz hp hZ
  have hFun : z=(fun _ => 1/(k:ℝ)) := funext hEq
  refine ⟨⟨k,hk,hK,fun _ => rfl,hN,hV,hI,?_,hU⟩,rfl⟩
  simpa only [hFun] using hT

#print axioms uniform_large_clique_is_plane
end
end FKS
