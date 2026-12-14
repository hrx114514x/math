import Suite.FKSGroupCapacityPlaneApply
import Suite.FKSGroupCapacityLiftScore
import Suite.FKSGroupCapacityOptimalLaw
import Suite.FKSRetainBudgetComplete

namespace FKS
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
variable {V E U P G : Type}
  [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]
  [DecidableEq U] [Fintype U] [DecidableEq P] [Fintype P] [DecidableEq G] [Fintype G]
variable {ed : E→Finset V} {cap : V→ℕ} {x : E→ℝ}

/-- The one-per-component optimal-score hypothesis follows from
actual lifted support equality and positive constant component prices. -/
theorem CloneRefinement.projected_plane_selections_optimal
    (C : CloneRefinement ed cap x U P) (group : E→G) (price : E→ℝ)
    (hne : ∀ e,(ed e).Nonempty) (hPrice : ∀ e,0<price e)
    (hSupp : SupportsCapacityPrice ed cap price (fun e => discount (ed e).card*x e))
    (hDis : ∀ p q,group (C.origin p)≠group (C.origin q)→Disjoint (C.cloned p) (C.cloned q))
    (hSame : ∀ p q,group (C.origin p)=group (C.origin q)→price (C.origin p)=price (C.origin q))
    (hx : ∀ e,0<x e)
    (S : ∀ g,SupportedPlane (fun p : {p // group (C.origin p)=g} => C.cloned p.1)
      (fun p => C.weight p.1)) :
    ∀ sel : G→E,(∀ g,group (sel g)=g)→capacityPrice price ((Finset.univ : Finset G).image sel)=
      ∑ e,price e*(discount (ed e).card*x e) := by
  classical
  let M := ∑ e,price e*(discount (ed e).card*x e)
  let w (p : P) := price (C.origin p)
  let lab (p : P) := group (C.origin p)
  have hNE (p : P) : (C.cloned p).Nonempty := by
    apply Finset.card_pos.mp
    rw [C.origin_rank]
    exact (hne _).card_pos
  have hB (m : Finset P) (hm : Matching C.cloned m) : capacityPrice w m≤M := by
    have H := C.lift_support_price price hSupp m hm
    rwa [C.lift_fractional_price_exact] at H
  obtain ⟨p,hp,hpM⟩ := general_nonuniform_FKS C.cloned hNE C.weight C.weight_feasible
  have hmean : (∑ p',w p'*marginal p p')=M := by
    simp_rw [hpM]
    exact C.lift_fractional_price_exact price
  have hPos : ∃ m,0<p m := by
    by_contra! H
    have Hz (m : Finset P) : p m=0 := le_antisymm (H m) (hp.1 m)
    have HE := hp.2.1
    simp [Hz] at HE
  obtain ⟨m,hmass⟩ := hPos
  have hm := hp.2.2 m hmass
  have Hgt : capacityPrice w m=M := by
    apply le_antisymm (hB m hm)
    by_contra! Hlt
    have Hscore (n : Finset P) : p n*capacityPrice w n≤p n*M := by
      by_cases H : p n=0
      · simp [H]
      · exact mul_le_mul_of_nonneg_left (hB n (hp.2.2 n (lt_of_le_of_ne (hp.1 n) (Ne.symm H)))) (hp.1 n)
    have H := Finset.sum_lt_sum (s:=(Finset.univ : Finset (Finset P))) (fun n _ => Hscore n)
      ⟨m,Finset.mem_univ _,mul_lt_mul_of_pos_left Hlt hmass⟩
    rw [capacity_price_expectation,hmean,← Finset.sum_mul,hp.2.1,one_mul] at H
    exact (lt_irrefl _) H
  have Hhit (g : G) : ∃ a∈m,lab a=g := by
    by_contra! H
    have HC := (S g).label_count
    have hpos : 0<Fintype.card {p // group (C.origin p)=g} := by omega
    obtain ⟨a⟩ := Fintype.card_pos_iff.mp hpos
    have Ha : lab a.1=g := a.2
    have hmnew : Matching C.cloned (insert a.1 m) := by
      intro r hr s hs hrs
      rcases Finset.mem_insert.mp hr with rfl|hr <;> rcases Finset.mem_insert.mp hs with rfl|hs
      · exact (hrs rfl).elim
      · exact hDis _ _ (fun H' => H s hs (H'.symm.trans Ha))
      · exact hDis _ _ (fun H' => H r hr (H'.trans Ha))
      · exact hm r hr s hs hrs
    have Hb := hB _ hmnew
    have hnot : a.1∉m := fun h => H _ h Ha
    unfold capacityPrice at Hb Hgt
    rw [Finset.sum_insert hnot] at Hb
    have hwp : 0<w a.1 := hPrice _
    linarith only [Hb,Hgt,hwp]
  choose pick hmem hgrp using Hhit
  have Huniq (r s : P) (hr : r∈m) (hs : s∈m) (HL : lab r=lab s) : r=s := by
    by_contra Hne
    let r' : {a // group (C.origin a)=lab r} := ⟨r,rfl⟩
    let s' : {a // group (C.origin a)=lab r} := ⟨s,HL.symm⟩
    have Hss := (S (lab r)).line_intersection r' s' (fun H => Hne (congrArg Subtype.val H))
    change (C.cloned r∩C.cloned s).card=1 at Hss
    rw [Finset.disjoint_iff_inter_eq_empty.mp (hm r hr s hs Hne),Finset.card_empty] at Hss
    omega
  have Heq : (Finset.univ : Finset G).image pick=m := by
    ext a
    constructor
    · intro H
      obtain ⟨g,_,rfl⟩ := Finset.mem_image.mp H
      exact hmem g
    · intro H
      have HA := Huniq (pick (lab a)) a (hmem _) H (hgrp _)
      exact Finset.mem_image.mpr ⟨lab a,Finset.mem_univ _,HA⟩
  have Hpick : Function.Injective pick := fun g f H =>
    (hgrp g).symm.trans ((congrArg lab H).trans (hgrp f))
  intro sel hs
  have Hsel : Function.Injective sel := fun g f H =>
    (hs g).symm.trans ((congrArg group H).trans (hs f))
  have Hgoal : ∑ g,price (sel g)=∑ g,w (pick g) := by
    apply Finset.sum_congr rfl
    intro g _
    obtain ⟨q,hq⟩ := C.origin_surjective_on_positive (sel g) (hx _)
    rw [← hq]
    exact hSame q (pick g) (by change lab q=lab (pick g); rw [hgrp]; simpa [lab,hq] using hs g)
  unfold capacityPrice at Hgt ⊢
  rw [← Heq,Finset.sum_image Hpick.injOn] at Hgt
  rw [Finset.sum_image Hsel.injOn,Hgoal]
  exact Hgt

#print axioms CloneRefinement.projected_plane_selections_optimal
end
end FKS
