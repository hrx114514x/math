import Suite.FranklHeldOrientationJointResidue
import Suite.FranklHeldOrientationUnionPrefix
import Suite.FranklHeldOrientationUnionPosterior
import Suite.FranklHeldOrientationHistoricalCountReference

namespace FranklHeldOrientationUnionGlobal
open Real Set Finset FranklV22YZReceiptFuture FranklV22YZExteriorS4JPre
open FranklV22YZLateS30LiteralPrefix FranklV22YZExteriorHistoricalSeed
open FranklV22YZExteriorActualPhysicalMarkedReceipt FranklV22YZExteriorHeldReference
open FranklHeldOrientationEtaThinning FranklHeldOrientationUnionPrefix
open FranklHeldOrientationUnionPosterior FranklHeldOrientationJointResidue
open Classical
noncomputable section
local notation "hc" => FranklV22YZReceiptFuture.cond
set_option maxHeartbeats 3500000

def TC {Ω I B : Type*} [Fintype Ω] [Fintype I] [Fintype B] [DecidableEq I] [DecidableEq B]
    (w : Ω→ℝ) (V : Ω→I→B) : ℝ := (∑ i,hObs w (fun z=>V z i))-hObs w V

theorem pair_entropy_symmetric {C D : Type*} [Fintype C] [Fintype D] [DecidableEq C] [DecidableEq D]
    {Ω : Type*} [Fintype Ω] (w : Ω→ℝ) (w0 : ∀ z,0≤w z) (c : Ω→C) (d : Ω→D) :
    hObs w d+hc w c d=hObs w c+hc w d c := by
  unfold FranklV22YZReceiptFuture.cond
  have S := det_relabel_equal w w0 (pair d c) (pair c d)
    ⟨Prod.swap,rfl⟩ ⟨Prod.swap,rfl⟩
  linarith only [S]

theorem tc_with_conditional_residue {Ω I A B : Type*}
    [Fintype Ω] [Fintype I] [Fintype A] [Fintype B] [DecidableEq I] [DecidableEq A] [DecidableEq B]
    (w : Ω→ℝ) (w0 : ∀ z,0≤w z) (w1 : ∑ z,w z=1)
    (df : Ω) (G : Ω→I→A) (U : Ω→I→B) :
    TC w U + jointResidue w df G U =
      TC w G + (∑ i,hc w (fun z=>U z i) (fun z=>G z i))-hc w U G := by
  rw [joint_residue_entropy_identity w w0 w1]
  have L := pair_entropy_symmetric w w0 G U
  have S : (∑ i,(hObs w (fun z=>U z i)+hc w (fun z=>G z i) (fun z=>U z i))) =
      (∑ i,(hObs w (fun z=>G z i)+hc w (fun z=>U z i) (fun z=>G z i))) :=
    sum_congr rfl (fun i _=>pair_entropy_symmetric w w0 (fun z=>G z i) (fun z=>U z i))
  rw [sum_add_distrib,sum_add_distrib] at S
  unfold TC
  linarith only [L,S]

theorem deterministic_total_correlation_difference {Ω I A B : Type*}
    [Fintype Ω] [Fintype I] [Fintype A] [Fintype B] [DecidableEq I] [DecidableEq A] [DecidableEq B]
    (w : Ω→ℝ) (w0 : ∀ z,0≤w z) (K : Ω→I→A) (G : Ω→I→B)
    (f : I→A→B) (D : ∀ z i,G z i=f i (K z i)) :
    (∑ i,hc w (fun z=>K z i) (fun z=>G z i))-(hObs w K-hObs w G)=
      TC w K-TC w G := by
  have S (i : I) : hc w (fun z=>K z i) (fun z=>G z i) =
      hObs w (fun z=>K z i)-hObs w (fun z=>G z i) := by
    unfold FranklV22YZReceiptFuture.cond
    rw [det_relabel_equal w w0 _ (fun z=>K z i) ⟨Prod.snd,rfl⟩
      ⟨fun k=>(f i k,k),by funext z; exact Prod.ext (D z i) rfl⟩]
  simp_rw [S]
  rw [sum_sub_distrib]
  unfold TC
  ring

theorem actual_tilted_union_branch_with_site_cap {A : Type*} [Fintype A] {M N j : ℕ}
    (p : A→ℝ) (p0 : ∀ z,0≤p z) (p1 : ∑ z,p z=1) (d : A×A)
    (H : A→Fin M→Bool) (X : A→Fin N→Bool) (J : j≠0)
    (df : (A×A)×(Fin j→A×A)) (R : ∀ i,originalHighSitePresence p H i∈Ioo (0:ℝ) 1)
    (e : ℝ) (E : ∀ i,eta (sourceThinning j) (positiveCountOne (originalHighSitePresence p H i))≤e) :
    let w := retainedSourceAndReturns p d H X j
    let U := fun z i=>retainedHighPoolBit (j:=j) H i z
    let G := sourceHighUnion H ∘ Prod.fst
    let K := actualSourceHighCount H ∘ Prod.fst
    TC w U + jointResidue w df G U ≤ TC w G+e*(TC w K-TC w G)+conditionalTC w U K := by
  dsimp only
  let w := retainedSourceAndReturns p d H X j
  let U := fun z i=>retainedHighPoolBit (j:=j) H i z
  let G := sourceHighUnion H ∘ (Prod.fst : (A×A)×(Fin j→A×A)→A×A)
  let K := actualSourceHighCount H ∘ (Prod.fst : (A×A)×(Fin j→A×A)→A×A)
  let L := sourceHighUnionCountPrefix (j:=j) H
  let c := historicalHighCountAt (j:=j) H
  let u := historicalHighPoolAt (j:=j) H
  have W := retained_original_and_returns_normalized p p0 p1 d H X j
  have GU (i : Fin M) : u i.val=(fun z=>U z i) := by
    funext z
    simp [u,U,historicalHighPoolAt,i.isLt]
  have GC (i : Fin M) : c i.val=(fun z=>K z i) := by
    funext z
    simp [c,K,historicalHighCountAt,actualSourceHighCount,i.isLt]
  have T (i : Fin M) :
      hc w (fun z=>U z i) (fun z=>G z i)-hc w (u i) (L i) ≤
        e*(hc w (fun z=>K z i) (fun z=>G z i)-hc w (c i) (L i)) := by
    let obs (z : A×A) :=
      (sourceHighUnion H z,fun l : Fin M=>if l.val < i.val then some (countBit (H z.1 l) (H z.2 l)) else none)
    let down (r : (Fin M→Bool)×(Fin M→Option (Fin 3))) := r.1 i
    have FK : L i = obs ∘ Prod.fst := rfl
    rw [FK,GU i,GC i]
    exact actual_union_conditioned_site_information p p0 p1 d H X J i obs df down
      (fun _=>rfl) (R i) e (E i)
  have S := sum_le_sum (s:=univ) (fun i _=>T i)
  simp only [←mul_sum,sum_sub_distrib] at S
  rw [Fin.sum_univ_eq_sum_range (fun i=>hc w (u i) (L i)),
    Fin.sum_univ_eq_sum_range (fun i=>hc w (c i) (L i))] at S
  have B := actual_union_conditioned_prefix p p0 p1 d H X J df
  change (∑ i∈range M,hc w (c i) (L i))=hObs w K-hObs w G ∧
    (∑ i∈range M,hc w (u i) (L i))≤hc w U G+conditionalTC w U K at B
  rw [B.1,deterministic_total_correlation_difference w W.1 K G
    (fun _ k=>decide (k≠0)) (fun _ _=>rfl)] at S
  change TC w U+jointResidue w df G U≤_
  rw [tc_with_conditional_residue w W.1 W.2 df G U]
  linarith only [S,B.2]

end
end FranklHeldOrientationUnionGlobal
#print axioms FranklHeldOrientationUnionGlobal.actual_tilted_union_branch_with_site_cap
