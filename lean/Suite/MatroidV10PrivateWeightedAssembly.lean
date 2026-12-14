import Suite.MatroidV10PrivateLocalWeighted

namespace MatroidBounds
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 0
attribute [local instance] Classical.propDecidable
variable {E V C G : Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
  [Fintype C] [DecidableEq C] [Fintype G] [DecidableEq G]

/-- The full weighted charge after the private_slots §5 insertion
    conclusions have been established. The normalized pair constraints
    are explicit; membership in the original group optimum is not
    assumed. -/
theorem private_weighted_assignment_assembly
    (ed : E → Finset V) (color : V → C) (d : ℕ) (hd : 0<d)
    (hMatch : ∀ e c,∃! v,v∈ed e ∧ color v=c)
    (hK : ∀ e,(ed e).card=d+1)
    (x : E → ℝ) (hx : ∀ e,0<x e)
    (hCap : ∀ v,rankLoad x (Finset.univ.filter (fun e => v∈ed e))≤1)
    (assign : E → G) (A : G → Finset E) (q : E → ℝ) (p : G → ℝ)
    (hq : ∀ e,0≤q e) (hp : ∀ g,0<p g)
    (hA : ∀ g, A g⊆Finset.univ.filter (fun e => assign e=g))
    (hLarge : ∀ g,2<rankLoad x (A g))
    (hUnit : ∀ g e, e∈A g → q e=p g)
    (hBound : ∀ e, q e≤p (assign e))
    (hPair : ∀ e f, assign e=assign f → Disjoint (ed e) (ed f) →
      q e+q f≤p (assign e)) :
    (∑ e : E,x e*q e)≤(d:ℝ)*∑ g : G,p g := by
  classical
  let row (g : G) := (Finset.univ : Finset E).filter (fun e => assign e=g)
  have hGroup (g : G) : (∑ e ∈ row g,x e*q e)≤(d:ℝ)*p g := by
    let W := {e : E // e∈row g}
    letI : Fintype W := Fintype.ofFinset (row g) (fun _ => Iff.rfl)
    let edge (e : W) := ed e.val
    let w (e : W) := x e.val
    let price (e : W) := q e.val/p g
    let units := (A g).subtype (fun e => e∈row g)
    have hu : (Finset.univ : Finset W)=(row g).subtype (fun e => e∈row g) := by
      ext e
      simp only [Finset.mem_univ,Finset.mem_subtype,true_iff]
      exact (@Finset.mem_subtype E (fun e => e∈row g) _ (row g) e).2 e.property
    have hOwner (e : W) : assign e.val=g := (Finset.mem_filter.mp e.property).2
    have hFeas : price∈privatePriceFeasible (fun e f => Disjoint (edge e) (edge f)) units := by
      refine ⟨fun e => ⟨div_nonneg (hq e.val) (hp g).le,(div_le_iff₀ (hp g)).mpr ?_⟩,?_⟩
      · simpa only [one_mul,hOwner] using hBound e.val
      · refine ⟨?_,?_⟩
        · intro e he
          have h := hUnit g e.val (Finset.mem_subtype.mp he)
          simp [price,h,(hp g).ne']
        · intro e f h
          change q e.val/p g+q f.val/p g≤1
          rw [← add_div]
          have hh := hPair e.val f.val ((hOwner e).trans (hOwner f).symm) h
          rw [hOwner e] at hh
          exact (div_le_iff₀ (hp g)).mpr (by simpa using hh)
    have hC (v : V) : rankLoad w (Finset.univ.filter (fun e => v∈edge e))≤1 := by
      unfold rankLoad
      rw [Finset.sum_filter,hu]
      change (∑ e ∈ (row g).subtype (fun e => e∈row g),if v∈ed e.val then x e.val else 0)≤1
      rw [Finset.sum_subtype_eq_sum_filter (fun e : E => if v∈ed e then x e else 0)]
      simp only [Finset.filter_eq_self.mpr (fun _ h => h)]
      rw [← Finset.sum_filter]
      exact (Finset.sum_le_sum_of_subset_of_nonneg (fun e he => Finset.mem_filter.mpr
        ⟨Finset.mem_univ _,(Finset.mem_filter.mp he).2⟩) (fun e _ _ => (hx e).le)).trans (hCap v)
    have hU : 2<rankLoad w units := by
      unfold rankLoad units w
      rw [Finset.sum_subtype_eq_sum_filter x,Finset.filter_eq_self.mpr (hA g)]
      exact hLarge g
    have hL := private_local_weighted_compatible_bound edge color d hd
      (fun e => hMatch e.val) (fun e => hK e.val) w (fun e => hx e.val) hC units hU price hFeas
    change (∑ e : W,x e.val*(q e.val/p g)) ≤ d at hL
    rw [hu,Finset.sum_subtype_eq_sum_filter (fun e : E => x e*(q e/p g))] at hL
    simp only [Finset.filter_eq_self.mpr (fun _ h => h)] at hL
    simp only [← mul_div_assoc,← Finset.sum_div] at hL
    exact (div_le_iff₀ (hp g)).mp hL
  have hh := Finset.sum_le_sum (s := (Finset.univ : Finset G)) (fun g _ => hGroup g)
  have hAll : (∑ g : G,∑ e ∈ row g,x e*q e)=∑ e : E,x e*q e :=
    Finset.sum_fiberwise Finset.univ assign (fun e => x e*q e)
  rw [hAll,← Finset.mul_sum] at hh
  exact hh

#print axioms private_weighted_assignment_assembly
end
end MatroidBounds
