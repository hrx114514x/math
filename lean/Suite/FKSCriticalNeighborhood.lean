import Suite.FKSCriticalMinimal

namespace FKS
open scoped BigOperators
open Set
noncomputable section
set_option maxHeartbeats 0
set_option linter.unusedSectionVars false
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]

def closedNeighbors (edges : E → Finset V) (e : E) : Finset E :=
  blockers edges Finset.univ e

theorem maximalWeight_meets (edges : E → Finset V) (he : ∀ e, (edges e).Nonempty)
    (w : E → ℝ) (hpos : ∀ e, 0 < w e) (m : Finset E)
    (hm : MaximalWeight edges w m) (e : E) : (blockers edges m e).Nonempty := by
  classical
  have h := optimum_exchange_bound edges w m {e} he hm (by simp [Matching])
  simp only [Finset.sum_singleton,Finset.singleton_biUnion] at h
  by_contra! hz
  rw [Finset.not_nonempty_iff_eq_empty.mp hz,Finset.sum_empty] at h
  exact (hpos e).not_le h

theorem law_meets_neighborhood (edges : E → Finset V) (he : ∀ e, (edges e).Nonempty)
    (w : E → ℝ) (hpos : ∀ e, 0 < w e) (p : Finset E → ℝ) (hp : Law edges p)
    (hopt : ∀ m, 0 < p m → MaximalWeight edges w m) (e : E) :
    1 ≤ ∑ f ∈ closedNeighbors edges e, marginal p f := by
  have hm (m : Finset E) :
      p m ≤ ∑ f ∈ closedNeighbors edges e, if f∈m then p m else 0 := by
    by_cases heq : p m=0
    · simp [heq]
    have hpm : 0 < p m := lt_of_le_of_ne (hp.1 m) (Ne.symm heq)
    obtain ⟨a,ha⟩ := maximalWeight_meets edges he w hpos m (hopt m hpm) e
    have ham := (Finset.mem_filter.mp ha).1
    have has : a∈closedNeighbors edges e :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp ha).2⟩
    have hle := Finset.single_le_sum
      (f := fun f => if f∈m then p m else 0)
      (fun i _ => by change 0 ≤ (if i∈m then p m else 0); split <;> simp [hp.1]) has
    simpa [ham] using hle
  have hh := Finset.sum_le_sum (s := Finset.univ) (fun m _ => hm m)
  rw [hp.2.1,Finset.sum_comm] at hh
  exact hh

private theorem discount_le_one {n : ℕ} (hn : 1 ≤ n) : discount n ≤ 1 := by
  by_cases h : n=1
  · subst n
    norm_num [discount,rankFactor]
  · have h2 : (2 : ℝ) ≤ n := by exact_mod_cast (show 2≤n by omega)
    have h3 : (0 : ℝ) ≤ 1/(n:ℝ) := by positivity
    have hr : 1 ≤ rankFactor n := by unfold rankFactor; linarith
    simpa [discount] using one_div_le_one_div_of_le zero_lt_one hr

theorem strict_closed_load (edges : E → Finset V) (he : ∀ e, (edges e).Nonempty)
    (x : E → ℝ) (hx : Feasible edges x) (t : ℝ) (ht : 0 < t) (ht1 : t < 1)
    (p : Finset E → ℝ) (hm : ∀ e, marginal p e=t*(discountMap edges x) e)
    (hload : ∀ e, 1 ≤ ∑ f ∈ closedNeighbors edges e, marginal p f) :
    (∀ e, 1 < ∑ f ∈ closedNeighbors edges e, (discountMap edges x) f) ∧
    (∀ e, 2 ≤ (edges e).card) := by
  classical
  have hstrict (e : E) : 1 < ∑ f ∈ closedNeighbors edges e, (discountMap edges x) f := by
    have hf := hload e
    simp_rw [hm,← Finset.mul_sum] at hf
    have hf' : 0 < ∑ f ∈ closedNeighbors edges e, (discountMap edges x) f :=
      pos_of_mul_pos_right (zero_lt_one.trans_le hf) ht.le
    have hh := mul_pos (sub_pos.mpr ht1) hf'
    linarith only [hf, hh, show
      (1-t)*(∑ f ∈ closedNeighbors edges e, (discountMap edges x) f) =
      (∑ f ∈ closedNeighbors edges e, (discountMap edges x) f) -
      t*(∑ f ∈ closedNeighbors edges e, (discountMap edges x) f) by ring]
  refine ⟨hstrict,?_⟩
  intro e
  have hc := Finset.card_pos.mpr (he e)
  by_contra! hf
  have he1 : (edges e).card=1 := by omega
  obtain ⟨v,hv⟩ := Finset.card_eq_one.mp he1
  have heq : closedNeighbors edges e = vertexRow edges v := by
    ext i
    simp [closedNeighbors,blockers,vertexRow,hv]
  have hdisc : ∀ f, discount (edges f).card ≤ 1 := fun f => discount_le_one (Finset.card_pos.mpr (he f))
  have hle : (∑ f ∈ vertexRow edges v, (discountMap edges x) f) ≤
      ∑ f ∈ vertexRow edges v, x f := by
    apply Finset.sum_le_sum
    intro i _
    change discount (edges i).card * x i ≤ x i
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (hdisc i) (hx.1 i)
  exact (hstrict e).not_le (heq ▸ hle.trans (hx.2 v))

def closedSurplus (edges : E → Finset V) (y : E → ℝ) : ℝ :=
  ∑ e, y e * ((∑ f ∈ closedNeighbors edges e, y f)-1)

theorem critical_surplus_strict (edges : E → Finset V) [Nonempty E]
    (y : E → ℝ) (hy : ∀ e, 0 < y e)
    (hcl : ∀ e, 1 < ∑ f ∈ closedNeighbors edges e, y f)
    (t : ℝ) (ht : 0 < t) (ht1 : t < 1) :
    0 < closedSurplus edges y ∧ closedSurplus edges (t • y) < t^2 * closedSurplus edges y := by
  constructor
  · exact Finset.sum_pos (fun e _ => mul_pos (hy e) (sub_pos.mpr (hcl e))) Finset.univ_nonempty
  · have h := surplus_scaling y (closedNeighbors edges) t
    change closedSurplus edges (t • y) = _ at h
    rw [h]
    have hp : 0 < ∑ e, y e := Finset.sum_pos (fun i _ => hy i) Finset.univ_nonempty
    have h0 := mul_pos (mul_pos ht (sub_pos.mpr ht1)) hp
    dsimp [closedSurplus]
    linarith only [h0]

structure CriticalDistribution (edges : E → Finset V) : Type where
  x : E → ℝ
  t : ℝ
  w : E → ℝ
  law : Finset E → ℝ
  extreme : x ∈ (fracSet edges).extremePoints ℝ
  fractional_pos : ∀ e, 0 < x e
  t_pos : 0 < t
  t_lt_one : t < 1
  weight_pos : ∀ e, 0 < w e
  law_valid : Law edges law
  marginals_exact : ∀ e, marginal law e = t*(discountMap edges x) e
  maximizing : ∀ m, 0 < law m → MaximalWeight edges w m
  active_independent : LinearIndependent ℝ (fun e : E => fun v :
    {v // MatroidBounds.rankLoad x (vertexRow edges v) = 1} => incidence edges v.val e)
  incidence_card : ∀ s : Finset E, s.card ≤ (s.biUnion edges).card
  closed_law_mass : ∀ e, 1 ≤ ∑ f ∈ closedNeighbors edges e, marginal law f
  closed_target_mass : ∀ e, 1 < ∑ f ∈ closedNeighbors edges e, (discountMap edges x) f
  no_singleton : ∀ e, 2 ≤ (edges e).card
  surplus_positive : 0 < closedSurplus edges (discountMap edges x)
  surplus_scaled_strict :
    closedSurplus edges (t • (discountMap edges x)) < t^2 * closedSurplus edges (discountMap edges x)

/-- FKS manuscript §2: independently prove the full critical setup and all
initial signs starting from any finite failure (and without LP duality). -/
theorem section_two_of_failure (edges : E → Finset V)
    (he : ∀ e, (edges e).Nonempty)
    (hfail : ∃ x ∈ fracSet edges, discountMap edges x ∉ LawHull edges) :
    ∃ (F : Type) (d : DecidableEq F) (f : Fintype F),
      letI := d
      letI := f
      ∃ ed : F → Finset V, (∀ e, (ed e).Nonempty) ∧ Nonempty (CriticalDistribution ed) := by
  classical
  obtain ⟨F,d,f,ed,hne,hbad,hdel⟩ := exists_deletion_safe_failure edges he hfail
  letI := d
  letI := f
  have hF : Nonempty F := by
    by_contra hF
    letI := not_nonempty_iff.mp hF
    obtain ⟨x,hx,hxout⟩ := hbad
    exact hxout (lawHull_simplex ed _ (fun i => isEmptyElim i) (by simp))
  letI := hF
  obtain ⟨x,t,w,p,hx,hxp,ht,ht1,hw,hp,hm,hopt,hcount⟩ := critical_of_deletions ed hne hbad hdel
  have h1 e := law_meets_neighborhood ed hne w hw p hp hopt e
  obtain ⟨h2,h3⟩ := strict_closed_load ed hne x hx.1 t ht ht1 p hm h1
  have hyp e : 0 < discountMap ed x e := mul_pos (discount_pos_of_edge _ (hne e)) (hxp e)
  obtain ⟨h4,h5⟩ := critical_surplus_strict ed _ hyp h2 t ht ht1
  exact ⟨F,d,f,ed,hne,⟨⟨x,t,w,p,hx,hxp,ht,ht1,hw,hp,hm,hopt,
    feasible_active_columns_independent ed x hx hxp,hcount,h1,h2,h3,h4,h5⟩⟩⟩

#print axioms section_two_of_failure
end
end FKS
