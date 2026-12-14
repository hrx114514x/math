import Suite.FKSGroupCapacityStrictReserve
import Suite.FKSGroupCapacityScore

namespace FKS
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
variable {V E : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]

theorem singleton_target_sum_add (ed : E→Finset V) (x : E→ℝ)
    (e : E) (v : V) (δ : ℝ) :
    (∑ f : OneEdge ed v,(x f.1+(if f.1=e then δ else 0))) =
      (∑ f : OneEdge ed v,x f.1)+(if ed e={v} then δ else 0) := by
  classical
  rw [Finset.sum_add_distrib]
  congr 1
  rw [← Finset.sum_subtype (Finset.univ.filter (fun j => ed j={v}))
      (fun j => by simp) (fun j => if j=e then δ else 0)]
  simp

/-- A fractional singleton at a point with a nonintegral nonsingleton
load can be strictly raised, even with all other marginal coordinates
fixed. In particular such a point is not supported by a positive price
on that singleton. -/
theorem capacity_support_singleton_requires_integer_big_load
    (ed : E→Finset V) (b : V→ℕ) (x h : E→ℝ)
    (hne : ∀ e,(ed e).Nonempty) (hx : CapacityFeasible ed b x)
    (hs : SupportsCapacityPrice ed b h (fun e => discount (ed e).card*x e))
    (e : E) (v : V) (hev : ed e={v}) (he : x e<1) (hh : 0<h e) :
    let L := ∑ f ∈ incidentEdges (fun f : BigEdge ed => ed f.1) v,x f.1
    L=(⌊L⌋₊:ℝ) := by
  classical
  let L (w : V) := ∑ f ∈ incidentEdges (fun f : BigEdge ed => ed f.1) w,x f.1
  change L v=(⌊L v⌋₊:ℝ)
  let u (w : V) := L w-(⌊L w⌋₊:ℝ)
  have hL (w : V) : 0≤L w := Finset.sum_nonneg (fun f _ => (hx.1 f.1).1)
  have hu (w : V) : 0≤u w := sub_nonneg.mpr (Nat.floor_le (hL w))
  by_contra hn
  have huv : 0<u v := lt_of_le_of_ne (hu v) (Ne.symm (sub_ne_zero.mpr hn))
  let δ := min (1-x e) (u v/3)
  have hδ : 0<δ := lt_min (sub_pos.mpr he) (div_pos huv (by norm_num))
  have hδ1 : δ≤1-x e := min_le_left _ _
  have hδ2 : δ≤u v/3 := min_le_right _ _
  let z (f : E) := x f+(if f=e then δ else 0)
  have hz (f : E) : 0≤z f ∧ z f≤1 := by
    by_cases H : f=e
    · subst f
      have hzE : z e=x e+δ := by simp [z]
      rw [hzE]
      exact ⟨add_nonneg (hx.1 e).1 hδ.le,by linarith only [hδ1]⟩
    · simpa [z,H] using hx.1 f
  have hzb (f : E) (H : 2≤(ed f).card) : z f=x f := by
    have hfe : f≠e := by intro Q; subst f; simp [hev] at H
    simp [z,hfe]
  have HZ (w : V) : (∑ f : OneEdge ed w,z f.1)≤(b w:ℝ)-((⌊L w⌋₊:ℝ)+2*u w/3) := by
    have Hload : L w+(∑ f : OneEdge ed w,x f.1)≤(b w:ℝ) :=
      (capacity_load_split ed x hne w).le.trans (hx.2 w)
    have Heq : L w=(⌊L w⌋₊:ℝ)+u w := by change L w=_+ (L w-_); ring
    have HQ : 2*u w/3 = u w-u w/3 := by ring
    rw [HQ]
    simp only [z,singleton_target_sum_add]
    by_cases H : w=v
    · subst w
      rw [hev,if_pos rfl]
      linarith only [Hload,Heq,hδ2]
    · have H' : ed e≠{w} := by simpa [hev,eq_comm] using H
      rw [if_neg H']
      have hQ : 0≤u w/3 := div_nonneg (hu w) (by norm_num)
      linarith only [Hload,Heq,hQ]
  obtain ⟨p,hp,hm⟩ := capacity_FKS_with_singleton_reserve ed b x z hne hx hz hzb HZ
  apply capacity_price_excludes_marginal_raise ed b h _ hs e hh δ hδ p hp
  intro f
  rw [hm]
  by_cases H : f=e
  · subst f
    simp [hev,z,discount,rankFactor]
  · simp [z,H]

#print axioms capacity_support_singleton_requires_integer_big_load
end
end FKS
