import Suite.FKSGroupCapacityUniformExtreme

namespace FKS
open scoped BigOperators
open Set
noncomputable section
set_option maxHeartbeats 0
set_option linter.unusedSectionVars false
variable {E : Type} [DecidableEq E] [Fintype E]

def BoundedSubsetLaw (k : ℕ) (p : Finset E → ℝ) : Prop :=
  (∀ m, 0≤p m) ∧ (∑ m,p m)=1 ∧ ∀ m, 0<p m → m.card≤k

def BoundedSubsetLawHull (k : ℕ) : Set (E → ℝ) :=
  {x | ∃ p : Finset E → ℝ, BoundedSubsetLaw k p ∧ ∀ e,marginal p e=x e}

def BoundedSubsetLawWeights (k : ℕ) : Set (Finset E → ℝ) :=
  stdSimplex ℝ (Finset E) ∩ ⋂ m : {m : Finset E // ¬m.card≤k}, {p | p m.val=0}

theorem boundedSubset_weights_iff (k : ℕ) (p : Finset E → ℝ) :
    p ∈ BoundedSubsetLawWeights k ↔ BoundedSubsetLaw k p := by
  simp only [BoundedSubsetLawWeights,Set.mem_inter_iff,Set.mem_iInter,Set.mem_setOf_eq,
    BoundedSubsetLaw,stdSimplex]
  constructor
  · rintro ⟨⟨hn,hs⟩,hz⟩
    exact ⟨hn,hs,fun m h => by by_contra hn; exact h.ne' (hz ⟨m,hn⟩)⟩
  · rintro ⟨hn,hs,hm⟩
    exact ⟨⟨hn,hs⟩,fun m => le_antisymm (le_of_not_gt fun hp => m.prop (hm _ hp)) (hn _)⟩

theorem boundedSubsetLawHull_compact (k : ℕ) : IsCompact (BoundedSubsetLawHull (E:=E) k) := by
  classical
  have H : BoundedSubsetLawHull (E:=E) k =
      (fun p : Finset E → ℝ => marginal p) '' BoundedSubsetLawWeights k := by
    ext x
    constructor
    · rintro ⟨p,hp,hx⟩
      exact ⟨p,(boundedSubset_weights_iff _ _).mpr hp,funext hx⟩
    · rintro ⟨p,hp,rfl⟩
      exact ⟨p,(boundedSubset_weights_iff _ _).mp hp,fun _ => rfl⟩
  rw [H]
  apply IsCompact.image _ (continuous_pi fun e => ?_)
  · exact (isCompact_stdSimplex (Finset E)).inter_right (isClosed_iInter fun m =>
      isClosed_eq (continuous_apply m.val) continuous_const)
  · unfold marginal
    apply continuous_finset_sum
    intro m _
    by_cases he : e∈m <;> simp only [he,if_true,if_false]
    · exact continuous_apply m
    · exact continuous_const

theorem boundedSubsetLawHull_convex (k : ℕ) : Convex ℝ (BoundedSubsetLawHull (E:=E) k) := by
  intro x hx y hy a b ha hb hab
  obtain ⟨p,hp,hx⟩ := hx
  obtain ⟨q,hq,hy⟩ := hy
  let r (m : Finset E) := a*p m+b*q m
  refine ⟨r,⟨fun m => add_nonneg (mul_nonneg ha (hp.1 m)) (mul_nonneg hb (hq.1 m)),?_,?_⟩,?_⟩
  · simp [r,Finset.sum_add_distrib,← Finset.mul_sum,hp.2.1,hq.2.1,hab]
  · intro m hm
    by_contra hbad
    have hpz : p m=0 := le_antisymm (le_of_not_gt fun h => hbad (hp.2.2 m h)) (hp.1 m)
    have hqz : q m=0 := le_antisymm (le_of_not_gt fun h => hbad (hq.2.2 m h)) (hq.1 m)
    simpa [r,hpz,hqz] using hm
  · intro e
    change marginal r e=a*x e+b*y e
    rw [← hx,← hy]
    simp only [marginal,r]
    rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro m _
    by_cases he : e∈m <;> simp_all

theorem uniformCapacitySet_compact (k : ℕ) : IsCompact (uniformCapacitySet (E:=E) k) := by
  let Q : Set (E→ℝ) := Set.pi Set.univ (fun _ => Set.Icc 0 1)
  have H : uniformCapacitySet (E:=E) k = Q ∩ {x : E→ℝ | (∑ e,x e)≤(k:ℝ)} := by
    ext x
    simp [Q,uniformCapacitySet,Set.mem_pi,Pi.le_def,forall_and]
  rw [H]
  exact (isCompact_univ_pi (fun _ => isCompact_Icc)).inter_right
    (isClosed_le (continuous_finset_sum _ (fun e _ => continuous_apply e)) continuous_const)

theorem uniformCapacitySet_convex (k : ℕ) : Convex ℝ (uniformCapacitySet (E:=E) k) := by
  intro x hx y hy a b ha hb hab
  change (∀ e, 0≤x e ∧ x e≤1) ∧ (∑ e,x e)≤(k:ℝ) at hx
  change (∀ e, 0≤y e ∧ y e≤1) ∧ (∑ e,y e)≤(k:ℝ) at hy
  refine ⟨?_,?_⟩
  · intro e
    change 0 ≤ a*x e+b*y e ∧ a*x e+b*y e≤1
    refine ⟨add_nonneg (mul_nonneg ha (hx.1 e).1) (mul_nonneg hb (hy.1 e).1),?_⟩
    have H₁ := mul_le_mul_of_nonneg_left (hx.1 e).2 ha
    have H₂ := mul_le_mul_of_nonneg_left (hy.1 e).2 hb
    linarith only [H₁,H₂,hab]
  · simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_add_distrib,← Finset.mul_sum]
    have H₁ := mul_le_mul_of_nonneg_left hx.2 ha
    have H₂ := mul_le_mul_of_nonneg_left hy.2 hb
    nlinarith only [H₁,H₂,hab]

theorem uniformCapacitySet_extreme_law (k : ℕ) :
    (uniformCapacitySet (E:=E) k).extremePoints ℝ ⊆ BoundedSubsetLawHull k := by
  classical
  intro x hx
  have Hbin := uniform_capacity_extreme_binary k x hx
  let m := Finset.univ.filter (fun e => x e=1)
  have Hsum : (∑ e,x e)=(m.card:ℝ) := by
    dsimp [m]
    rw [← Finset.sum_boole]
    apply Finset.sum_congr rfl
    intro e _
    rcases Hbin e with H | H <;> simp [H]
  have hk : m.card≤k := by
    have H : (∑ e,x e)≤(k:ℝ) := hx.1.2
    rw [Hsum] at H
    exact_mod_cast H
  let p (M : Finset E) : ℝ := if M=m then 1 else 0
  refine ⟨p,⟨?_,?_,?_⟩,?_⟩
  · intro M
    unfold p
    split <;> norm_num
  · simp [p]
  · intro M hM
    have he : M=m := by
      by_contra H
      simp [p,H] at hM
    simpa [he] using hk
  · intro e
    unfold marginal
    rw [Finset.sum_eq_single m]
    · rcases Hbin e with H | H <;> simp [p,m,H]
    · intro t _ hne
      simp [p,hne]
    · simp

/-- Exact realization of every [0,1] marginal vector of total at most
k by a random subset of size at most k, including zero capacity. -/
theorem uniform_capacity_marginal_law (k : ℕ) (x : E → ℝ)
    (hx : ∀ e, 0≤x e ∧ x e≤1) (hs : (∑ e,x e)≤(k:ℝ)) :
    ∃ p : Finset E → ℝ, BoundedSubsetLaw k p ∧ ∀ e,marginal p e=x e := by
  have H := convexHull_min (uniformCapacitySet_extreme_law (E:=E) k)
      (boundedSubsetLawHull_convex (E:=E) k)
  have HC := closure_minimal H (boundedSubsetLawHull_compact (E:=E) k).isClosed
  rw [closure_convexHull_extremePoints (uniformCapacitySet_compact (E:=E) k)
    (uniformCapacitySet_convex (E:=E) k)] at HC
  exact HC ⟨hx,hs⟩

#print axioms uniform_capacity_marginal_law
end
end FKS
