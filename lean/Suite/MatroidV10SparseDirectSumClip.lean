import Suite.MatroidV10SparseExceptionalClipping
import Suite.MatroidV10CriticalRankSet
import Suite.MatroidV10RigiditySlotFiber

namespace MatroidBounds
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 0
attribute [local instance] Classical.propDecidable
variable {E C : Type} [Fintype E] [DecidableEq E] [Fintype C]

/-- The compatible clipped vector for the original direct-sum ranks,
    not just their per-summand projections. The loss is exactly charged
    to exceptional local closure-slack terms. -/
theorem sparse_direct_sum_exceptional_clip
    (r : C → Finset E → ℕ) (n : C → ℕ) (part : ∀ c,E → Fin (n c))
    (loc : ∀ c,Fin (n c) → Finset E → ℕ)
    (hSplit : ∀ c F,r c F=∑ b,loc c b (F.filter (fun e => part c e=b)))
    (h0 : ∀ c b,loc c b ∅=0)
    (hM : ∀ c b,∀ ⦃A B⦄, A⊆B → loc c b A≤loc c b B)
    (hS : ∀ c b A B,loc c b (A∪B)+loc c b (A∩B)≤loc c b A+loc c b B)
    (x : E → ℝ) (hx : x∈commonRankSet r) (P : Finset E) :
    let D := Σ c : C, Fin (n c)
    let partSet (i : D) := Finset.univ.filter (fun e => part i.1 e=i.2)
    let localPick (i : D) := P.filter (fun e => part i.1 e=i.2)
    let localClose (i : D) := actualRankClosure (loc i.1 i.2) (localPick i)∩partSet i
    ∃ z : E → ℝ, (∀ e,0≤z e ∧ z e≤x e) ∧
      (∀ c F, Disjoint F (actualRankClosure (r c) P) →
        rankLoad z F≤finiteContractRank (r c) P F) ∧
      rankLoad x Finset.univ-rankLoad z Finset.univ ≤
        ∑ i ∈ (Finset.univ : Finset D).filter (fun i => 1<loc i.1 i.2 (partSet i)),
          ((loc i.1 i.2 (localPick i):ℝ)-rankLoad x (localClose i)) := by
  classical
  dsimp only
  let D := Σ c : C, Fin (n c)
  let dom (i : D) := Finset.univ.filter (fun e => part i.1 e=i.2)
  let pick (i : D) := P.filter (fun e => part i.1 e=i.2)
  let rr (i : D) := loc i.1 i.2
  let Cl (i : D) := actualRankClosure (rr i) (pick i)∩dom i
  have hPick (i : D) : pick i⊆dom i := by
    intro e he
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp he).2⟩
  have hLocal (i : D) (F : Finset E) (hSub : F⊆dom i) : rankLoad x F≤rr i F := by
    have hEq := direct_sum_same_part_rank (part i.1) (loc i.1) (r i.1) (hSplit i.1) (h0 i.1)
      F i.2 (fun e he => (Finset.mem_filter.mp (hSub he)).2)
    change rankLoad x F≤(loc i.1 i.2 F:ℝ)
    rw [← hEq]
    exact hx.2 _ _
  obtain ⟨z,hz,hRes,hLoss⟩ := sparse_exceptional_summands_clipping (Finset.univ : Finset D)
    dom pick rr hPick (fun i => hM i.1 i.2) (fun i => hS i.1 i.2) x hx.1 hLocal
  refine ⟨z,hz,?_,hLoss⟩
  intro c F hF
  have hRaw (b : Fin (n c)) :
      rankLoad z (F.filter (fun e => part c e=b))≤finiteContractRank (loc c b)
        (P.filter (fun e => part c e=b)) (F.filter (fun e => part c e=b)) := by
    let j : D := ⟨c,b⟩
    apply hRes j (Finset.mem_univ _)
    · intro e he
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp he).2⟩
    · apply Finset.disjoint_left.mpr
      intro e he heCl
      have heF := (Finset.mem_filter.mp he).1
      have hPart := (Finset.mem_filter.mp he).2
      have hcLoc := (Finset.mem_filter.mp ((Finset.mem_inter.mp heCl).1)).2
      have hRank : r c (insert e P)=r c P := by
        rw [hSplit,hSplit]
        apply Finset.sum_congr rfl
        intro a _
        rw [filter_part_insert]
        by_cases h : part c e=a
        · have hb : a=b := h.symm.trans hPart
          rw [if_pos h,hb]
          exact hcLoc
        · rw [if_neg h]
      exact Finset.disjoint_left.mp hF heF (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hRank⟩)
  have hMass : rankLoad z F=∑ b : Fin (n c),rankLoad z (F.filter (fun e => part c e=b)) :=
    (Finset.sum_fiberwise F (part c) z).symm
  have hRankSum : finiteContractRank (r c) P F =
      ∑ b : Fin (n c),finiteContractRank (loc c b) (P.filter (fun e => part c e=b))
        (F.filter (fun e => part c e=b)) := by
    let a (b : Fin (n c)) := loc c b (P.filter (fun e => part c e=b))
    let f (b : Fin (n c)) := loc c b ((F.filter (fun e => part c e=b))∪(P.filter (fun e => part c e=b)))
    have hLe (b : Fin (n c)) : a b≤f b := hM c b Finset.subset_union_right
    have hEq : ∑ b : Fin (n c),f b = r c (F∪P) := by
      rw [hSplit]
      apply Finset.sum_congr rfl
      intro b _
      unfold f
      rw [Finset.filter_union]
    have hEqP : ∑ b : Fin (n c), a b=r c P := (hSplit c P).symm
    have hAdd : (∑ b : Fin (n c),(f b-a b))+(∑ b : Fin (n c),a b)=∑ b : Fin (n c),f b := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun b _ => Nat.sub_add_cancel (hLe b))
    rw [hEq,hEqP] at hAdd
    change (∑ b : Fin (n c),(f b - a b))+r c P=r c (F∪P) at hAdd
    change r c (F∪P)-r c P=∑ b : Fin (n c),(f b - a b)
    omega
  rw [hMass,hRankSum,Nat.cast_sum]
  exact Finset.sum_le_sum (fun b _ => hRaw b)

#print axioms sparse_direct_sum_exceptional_clip
end
end MatroidBounds
