import Suite.PartiteCriticalActualLaw
import Suite.FKSCriticalMinimal

namespace FKS
open Set
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

def PartiteFourLocal (edges : E→Finset V) : Prop :=
  (∀ e,4≤(edges e).card) ∧ ∀ Q : Finset E,Q.Nonempty→
    (∀ e∈Q,∀ f∈Q,(edges e∩edges f).Nonempty) →
    ∃ T : Fin 4→Finset V, (Pairwise fun i j=>Disjoint (T i) (T j)) ∧
      ∀ i e,e∈Q→(edges e∩T i).card=1

def partiteDiscount (k : ℕ) : ℝ := 1/((k:ℝ)-1)

def partiteTarget (edges : E→Finset V) (x : E→ℝ) (e : E) : ℝ :=
  partiteDiscount (edges e).card*x e

theorem partite_discount_positive (k : ℕ) (h : 4≤k) : 0<partiteDiscount k := by
  have K : (4:ℝ)≤k := by exact_mod_cast h
  unfold partiteDiscount
  exact one_div_pos.mpr (by linarith only [K])

theorem partite_four_local_under_embedding {I : Type} [Fintype I] [DecidableEq I]
    (edges : E→Finset V) (loc : PartiteFourLocal edges) (emb : I↪E) :
    PartiteFourLocal (fun i=>edges (emb i)) := by
  refine ⟨fun i=>loc.1 (emb i),?_⟩
  intro Q q0 meet
  have hM : ∀ e∈Q.map emb,∀ f∈Q.map emb,(edges e∩edges f).Nonempty := by
    intro e he f hf
    obtain ⟨u,hu,rfl⟩:=Finset.mem_map.mp he
    obtain ⟨v,hv,rfl⟩:=Finset.mem_map.mp hf
    exact meet u hu v hv
  obtain ⟨T,D,hit⟩:=loc.2 (Q.map emb) q0.map hM
  exact ⟨T,D,fun i e he=>hit i (emb e) (Finset.mem_map.mpr ⟨e,he,rfl⟩)⟩

theorem partite_single_delete_lift (edges : E→Finset V) (x : E→ℝ) (e : E)
    (h : LawHull (fun i : {i : E // i≠e}=>edges i.val)
      (partiteTarget (fun i : {i : E // i≠e}=>edges i.val) (fun i=>x i.val))) :
    eraseCoord (partiteTarget edges x) e∈LawHull edges := by
  classical
  let K := {i : E // i≠e}
  let emb : K↪E := ⟨Subtype.val,Subtype.val_injective⟩
  obtain ⟨p,hp,hm⟩:=h
  let sample (S : Finset K) := S.map emb
  refine ⟨pushWeights sample p,pushWeights_law edges sample p hp.1 hp.2.1 ?_,?_⟩
  · intro S hs i hi j hj ij
    obtain ⟨a,ha,rfl⟩:=Finset.mem_map.mp hi
    obtain ⟨b,hb,rfl⟩:=Finset.mem_map.mp hj
    exact hp.2.2 S hs a ha b hb (fun eq=>ij (congrArg emb eq))
  · intro i
    rw [pushWeights_marginal]
    by_cases hi : i=e
    · subst i
      have hn (S : Finset K) : e∉sample S := fun h=>by
        obtain ⟨a,ha,ea⟩:=Finset.mem_map.mp h
        exact a.prop ea
      simp [hn,eraseCoord]
    · let j : K := ⟨i,hi⟩
      have mem (S : Finset K) : i∈sample S↔j∈S := by
        constructor
        · intro h
          obtain ⟨k,hk,he⟩:=Finset.mem_map.mp h
          have E : k=j := emb.injective he
          rwa [E] at hk
        · intro h
          exact Finset.mem_map.mpr ⟨j,h,rfl⟩
      simp only [mem,eraseCoord,if_neg hi]
      exact hm j

def PartiteUnitFailureAt (V : Type) [Fintype V] [DecidableEq V] (n : ℕ) : Prop :=
  ∃ (F : Type) (d : DecidableEq F) (f : Fintype F),
    letI := d
    letI := f
    Fintype.card F=n ∧
      ∃ edges : F→Finset V,PartiteFourLocal edges ∧
        ∃ x : F→ℝ,Feasible edges x ∧ partiteTarget edges x∉LawHull edges

/-- Actual minimal partite failure: the hereditary four-transversal
condition is transported across the true finite restriction, then
the supported radial law is constructed on the surviving labels. -/
theorem partite_actual_minimum_failure
    (edges : E→Finset V) (loc : PartiteFourLocal edges)
    (x : E→ℝ) (hx : Feasible edges x) (fail : partiteTarget edges x∉LawHull edges) :
    ∃ (F : Type) (d : DecidableEq F) (f : Fintype F),
      letI := d
      letI := f
      ∃ ed : F→Finset V,PartiteFourLocal ed ∧
        ∃ w : F→ℝ, Feasible ed w ∧ Nonempty (PartiteCriticalActualLaw ed (partiteTarget ed w)) := by
  classical
  have L : ∃ n,PartiteUnitFailureAt V n :=
    ⟨Fintype.card E,E,‹DecidableEq E›,‹Fintype E›,rfl,edges,loc,x,hx,fail⟩
  obtain ⟨F,d,f,card,ed,heed,w,wf,bad⟩:=Nat.find_spec L
  letI := d
  letI := f
  refine ⟨F,d,f,ed,heed,w,wf,partite_critical_actual_of_single_deletion ed
    (fun e=>Finset.card_pos.mp (by have H:=heed.1 e; omega)) (partiteTarget ed w)
    (fun e=>mul_nonneg (partite_discount_positive _ (heed.1 e)).le (wf.1 e)) bad ?_⟩
  intro e
  let I := {i : F // i≠e}
  let emb : I↪F := ⟨Subtype.val,Subtype.val_injective⟩
  let ee : I→Finset V := fun i=>ed (emb i)
  let ww : I→ℝ := fun i=>w (emb i)
  apply partite_single_delete_lift
  by_contra neg
  have Fp : PartiteFourLocal ee := partite_four_local_under_embedding ed heed emb
  have feas : Feasible ee ww := by
    refine ⟨fun i=>wf.1 (emb i),?_⟩
    intro v
    change (∑ i∈(Finset.univ:Finset I).filter (fun i=>v∈ee i),w (emb i))≤1
    rw [←Finset.sum_map]
    refine (Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun i _ _=>wf.1 i)).trans (wf.2 v)
    intro i hi
    obtain ⟨j,hj,rfl⟩:=Finset.mem_map.mp hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hj).2⟩
  have lt : Fintype.card I<Nat.find L := by
    rw [←card]
    exact Fintype.card_subtype_lt (x:=e) (fun g=>g rfl)
  exact Nat.find_min L lt ⟨I,inferInstance,inferInstance,rfl,ee,Fp,ww,feas,neg⟩

#print axioms partite_actual_minimum_failure
end
end FKS
