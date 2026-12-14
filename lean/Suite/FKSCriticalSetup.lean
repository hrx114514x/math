import Suite.FKSCriticalFace
import Suite.FKSActiveIncidence
import Suite.FKSExchange
import Mathlib.Analysis.Convex.KreinMilman

namespace FKS
open scoped BigOperators
open Set
noncomputable section
set_option maxHeartbeats 0
set_option linter.unusedSectionVars false
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]

def fracSet (edges : E → Finset V) : Set (E → ℝ) := {x | Feasible edges x}
def eraseCoord (x : E → ℝ) (e : E) : E → ℝ := fun i => if i=e then 0 else x i

def discountMap (edges : E → Finset V) : (E → ℝ) →ₗ[ℝ] (E → ℝ) where
  toFun x e := discount (edges e).card * x e
  map_add' x y := by funext i; simp [mul_add]
  map_smul' a x := by
    funext i
    change discount (edges i).card * (a * x i) = a * (discount (edges i).card * x i)
    ring

theorem apply_discountMap (edges : E → Finset V) (x : E → ℝ) (e : E) :
    discountMap edges x e = discount (edges e).card * x e := rfl

theorem continuous_discountMap (edges : E → Finset V) : Continuous (discountMap edges) := by
  apply continuous_pi
  intro e
  exact continuous_const.mul (continuous_apply e)

theorem discount_pos_of_edge (s : Finset V) (hs : s.Nonempty) : 0 < discount s.card :=
  one_div_pos.mpr (rankFactor_pos (Finset.card_pos.mpr hs))

theorem feasible_coordinate_le_one (edges : E → Finset V) (he : ∀ e, (edges e).Nonempty)
    (x : E → ℝ) (hx : Feasible edges x) (e : E) : x e ≤ 1 := by
  obtain ⟨v,hv⟩ := he e
  exact (Finset.single_le_sum (f := x) (fun i _ => hx.1 i)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ e,hv⟩)).trans (hx.2 v)

theorem fracSet_compact (edges : E → Finset V) (he : ∀ e, (edges e).Nonempty) :
    IsCompact (fracSet edges) := by
  have h : fracSet edges = Icc (0:E→ℝ) 1 ∩
      ⋂ v : V, {x | ∑ e ∈ vertexRow edges v, x e ≤ 1} := by
    ext x
    simp only [fracSet,Set.mem_setOf_eq,Set.mem_inter_iff,Set.mem_Icc,Set.mem_iInter]
    constructor
    · intro hx
      exact ⟨⟨hx.1,feasible_coordinate_le_one edges he x hx⟩,hx.2⟩
    · rintro ⟨⟨hx,_⟩,hy⟩
      exact ⟨hx,hy⟩
  rw [h]
  apply IsCompact.inter_right isCompact_Icc
  apply isClosed_iInter
  intro v
  apply isClosed_le _ continuous_const
  exact continuous_finset_sum _ (fun e _ => continuous_apply e)

theorem fracSet_convex (edges : E → Finset V) : Convex ℝ (fracSet edges) := by
  intro x hx y hy a b ha hb hab
  refine ⟨fun e => add_nonneg (mul_nonneg ha (hx.1 e)) (mul_nonneg hb (hy.1 e)), ?_⟩
  intro v
  change (∑ e ∈ vertexRow edges v, (a*x e + b*y e)) ≤ 1
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum]
  calc
    _ ≤ a*1+b*1 := add_le_add (mul_le_mul_of_nonneg_left (hx.2 v) ha)
      (mul_le_mul_of_nonneg_left (hy.2 v) hb)
    _ = 1 := by simpa using hab

theorem exists_extreme_failure (edges : E → Finset V) (he : ∀ e, (edges e).Nonempty)
    (h : ∃ x ∈ fracSet edges, discountMap edges x ∉ LawHull edges) :
    ∃ x ∈ (fracSet edges).extremePoints ℝ, discountMap edges x ∉ LawHull edges := by
  classical
  by_contra! hn
  obtain ⟨x,hx,hxout⟩ := h
  apply hxout
  let OK := (discountMap edges) ⁻¹' LawHull edges
  have yc : Convex ℝ OK := (lawHull_convex edges).linear_preimage (discountMap edges)
  have yz : IsClosed OK := (lawHull_compact edges).isClosed.preimage (continuous_discountMap edges)
  have hs : (fracSet edges).extremePoints ℝ ⊆ OK := fun x hx => hn x hx
  have ht : closure (convexHull ℝ ((fracSet edges).extremePoints ℝ)) ⊆ OK :=
    closure_minimal (convexHull_min hs yc) yz
  rw [closure_convexHull_extremePoints (fracSet_compact edges he) (fracSet_convex edges)] at ht
  exact ht hx

/-- The exact edge-deletion consequence of a counterexample with the fewest
edges: each deleted restriction has a law on the original labels padded by
zero in the removed coordinate. -/
def DeletionSafe (edges : E → Finset V) : Prop :=
  ∀ x ∈ fracSet edges, ∀ e, eraseCoord (discountMap edges x) e ∈ LawHull edges

/-- The critical setup of the manuscript, under the ordinary edge deletion
hypothesis. It produces the actual matching law and supporting prices. -/
theorem critical_of_deletions (edges : E → Finset V) (he : ∀ e, (edges e).Nonempty)
    (hfail : ∃ x ∈ fracSet edges, discountMap edges x ∉ LawHull edges)
    (hdel : DeletionSafe edges) :
    ∃ (x : E → ℝ) (t : ℝ) (w : E → ℝ) (p : Finset E → ℝ),
      x ∈ (fracSet edges).extremePoints ℝ ∧ (∀ e, 0 < x e) ∧
      0 < t ∧ t < 1 ∧ (∀ e, 0 < w e) ∧ Law edges p ∧
      (∀ e, marginal p e = t * (discountMap edges x) e) ∧
      (∀ m, 0 < p m → MaximalWeight edges w m) ∧
      (∀ s : Finset E, s.card ≤ (s.biUnion edges).card) := by
  classical
  obtain ⟨x,hx,hout⟩ := exists_extreme_failure edges he hfail
  let y := discountMap edges x
  have hp (e : E) : 0 < x e := by
    apply lt_of_le_of_ne (hx.1.1 e)
    intro h
    apply hout
    have hh : eraseCoord y e = y := by
      funext i
      by_cases hi : i=e
      · subst i
        simp [eraseCoord,y,apply_discountMap,← h]
      · simp [eraseCoord,hi]
    have he' := hdel x hx.1 e
    change eraseCoord y e ∈ LawHull edges at he'
    rwa [hh] at he' 
  have hy (e : E) : 0 < y e := mul_pos (discount_pos_of_edge _ (he e)) (hp e)
  obtain ⟨t,ht0,ht1,hmem,hboundary⟩ := lawHull_radial_contact edges y (fun e => (hy e).le) hout
  obtain ⟨w,hw,hmax⟩ := lawHull_support_objective edges (t • y) hboundary
  have hn (e : E) : 0 ≤ w e := by
    have h := hmax _ (lawHull_erase_coord edges (t • y) hmem e)
    rw [objective_erase] at h
    have hh : 0 ≤ w e * (t * y e) := by
      change objective w (t • y) - w e * (t * y e) ≤ objective w (t • y) at h
      linarith only [h]
    exact nonneg_of_mul_nonneg_left hh (mul_pos ht0 (hy e))
  have hex : ∃ e, w e ≠ 0 := by
    by_contra hcase
    apply hw
    funext e
    by_contra hne
    exact hcase ⟨e,hne⟩
  obtain ⟨e0,h0⟩ := hex
  have hwY : 0 < objective w y := by
    unfold objective
    exact Finset.sum_pos' (fun e _ => mul_nonneg (hn e) (hy e).le)
      ⟨e0,Finset.mem_univ _,mul_pos (lt_of_le_of_ne (hn e0) (Ne.symm h0)) (hy e0)⟩
  have hwp (e : E) : 0 < w e := by
    apply lt_of_le_of_ne (hn e)
    intro hwzero
    have hd := hmax _ (hdel x hx.1 e)
    change objective w (fun i => if i=e then 0 else y i) ≤ objective w (t • y) at hd
    rw [objective_erase,objective_smul,← hwzero,zero_mul,sub_zero] at hd
    have hin := mul_pos (sub_pos.mpr ht1) hwY
    nlinarith only [hd,hin]
  obtain ⟨p,hlaw,hmass⟩ := hmem
  have heq : marginal p = t • y := funext hmass
  have hface : ∀ m, 0 < p m → MaximalWeight edges w m := by
    refine fun m hm => ⟨hlaw.2.2 _ hm, equal_face_support edges p hlaw w ?_ _ hm⟩
    simpa only [heq] using hmax
  exact ⟨x,t,w,p,hx,hp,ht0,ht1,hwp,hlaw,hmass,hface,
    feasible_critical_forest edges x hx hp⟩

#print axioms exists_extreme_failure
#print axioms critical_of_deletions
end
end FKS
