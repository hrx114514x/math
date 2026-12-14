import Suite.FKSGroupCapacitySampleUnion

namespace FKS
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 0
set_option linter.unusedSectionVars false
variable {E V : Type} [DecidableEq E] [Fintype E] [DecidableEq V] [Fintype V]

/-- Assemble the joint law of the large edges and all singleton fibers.
Every original label is either a large edge or is in exactly one
singleton fiber; the capacity inequality is an exact cardinal identity. -/
theorem assemble_capacity_with_singletons
    (ed : E→Finset V) (cap : V→ℕ) (x : E→ℝ)
    (he : ∀ e,(ed e).Nonempty) {J : Type} [Fintype J]
    (base : J→Finset (BigEdge ed)) (w : J→ℝ)
    (hw : ∀ j,0≤w j) (hw1 : (∑ j,w j)=1)
    (q : J→∀ v,Finset (OneEdge ed v)→ℝ)
    (hq : ∀ j v m,0≤q j v m) (hq1 : ∀ j v, (∑ m,q j v m)=1)
    (hfit : ∀ j v m, 0<q j v m →
      projectedDegree (fun e : BigEdge ed => ed e.1) (base j) v + m.card ≤ cap v)
    (hbig : ∀ e : BigEdge ed, (∑ j,if e∈base j then w j else 0)=discount (ed e.1).card*x e.1)
    (hsingle : ∀ v (e : OneEdge ed v), (∑ j,w j*marginal (q j v) e)=x e.1) :
    ∃ Ω : Finset E→ℝ, CapacityLaw ed cap Ω ∧
      ∀ e,marginal Ω e=discount (ed e).card*x e := by
  classical
  obtain ⟨θ,Hθ,Hbase,Hpos,Hevent⟩ := joint_conditional_product
    (Slot := fun v : V => Finset (OneEdge ed v)) w hw q hq hq1
  let R := J × (∀ v,Finset (OneEdge ed v))
  let mass (z : R) := θ z.1 z.2
  let sample (z : R) := capacityCombinedSample ed (base z.1) z.2
  have Hmass : (∑ z,mass z)=1 := by
    rw [Fintype.sum_prod_type]
    simp only [mass,Hbase,hw1]
  let Ω := pushWeights sample mass
  have HO : CapacityLaw ed cap Ω := by
    refine pushWeights_capacity_law ed cap sample mass (fun z => Hθ z.1 z.2) Hmass ?_
    intro z hz v
    change projectedDegree ed (sample z) v≤cap v
    unfold sample
    rw [capacityCombinedDegree]
    exact hfit z.1 v (z.2 v) (Hpos z.1 z.2 hz v)
  refine ⟨Ω,HO,?_⟩
  intro e
  change marginal (pushWeights sample mass) e=_
  rw [pushWeights_marginal,Fintype.sum_prod_type]
  by_cases Hbig : 2≤(ed e).card
  · let b : BigEdge ed := ⟨e,Hbig⟩
    have HB := hbig b
    rw [← HB]
    apply Finset.sum_congr rfl
    intro j _
    by_cases H : b∈base j
    · have Hm (σ : ∀ v,Finset (OneEdge ed v)) : e∈sample (j,σ) :=
        (capacityCombinedMem_large ed (base j) σ b).mpr H
      simp only [H,if_true,Hm,mass,Hbase]
    · have Hm (σ : ∀ v,Finset (OneEdge ed v)) : e∉sample (j,σ) :=
        fun H' => H ((capacityCombinedMem_large ed (base j) σ b).mp H')
      simp [H,Hm]
  · have hE : (ed e).card=1 := by
      have he' := Finset.card_pos.mpr (he e)
      omega
    obtain ⟨v,hv⟩ := Finset.card_eq_one.mp hE
    let a : OneEdge ed v := ⟨e,hv⟩
    have HS := hsingle v a
    have HM (j : J) (σ : ∀ v,Finset (OneEdge ed v)) :
        e∈sample (j,σ) ↔ a∈σ v := capacityCombinedMem_single ed (base j) σ v a
    rw [hE,show discount 1=1 by norm_num [discount,rankFactor],one_mul,← HS]
    apply Finset.sum_congr rfl
    intro j _
    simp only [HM,mass]
    exact Hevent v (fun m => a∈m) j

#print axioms assemble_capacity_with_singletons
end
end FKS
