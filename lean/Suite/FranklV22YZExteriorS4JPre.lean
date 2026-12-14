import Suite.FranklV22YZReceiptFuture

namespace FranklV22YZExteriorS4JPre
open Finset FranklV22YZReceiptFuture
open scoped BigOperators
open Classical
local notation "hc" => FranklV22YZReceiptFuture.cond
set_option maxHeartbeats 800000
variable {Ω J A B R T : Type*} [Fintype Ω] [Fintype J] [Fintype A] [Fintype B]
  [Fintype R] [Fintype T]
  [DecidableEq J] [DecidableEq A] [DecidableEq B] [DecidableEq R] [DecidableEq T]

theorem conditional_entropy_pair_chain (p : Ω→ℝ) (p0 : ∀ z,0≤p z)
    (a : Ω→A) (b : Ω→B) (r : Ω→R) :
    hc p (pair a b) r = hc p a r+hc p b (pair r a) := by
  have H : hObs p (pair r (pair a b))=hObs p (pair (pair r a) b) :=
    det_relabel_equal p p0 _ _
      ⟨fun z=>((z.1,z.2.1),z.2.2),rfl⟩
      ⟨fun z=>(z.1.1,(z.1.2,z.2)),rfl⟩
  unfold FranklV22YZReceiptFuture.cond
  rw [H]
  ring

theorem conditional_entropy_redundant_prefix (p : Ω→ℝ) (p0 : ∀ z,0≤p z)
    (a : Ω→A) (b : Ω→B) (r : Ω→R) (t : Ω→T) (f : A→R) (decodes : ∀ z,r z=f (a z)) :
    hc p b (pair (pair r t) a) = hc p b (pair a t) := by
  have X : hObs p (pair (pair r t) a)=hObs p (pair a t) :=
    det_relabel_equal p p0 _ _
      ⟨fun z=>(z.2,z.1.2),rfl⟩
      ⟨fun z=>((f z.1,z.2),z.1),by funext z; simp [pair,decodes]⟩
  have Y : hObs p (pair (pair (pair r t) a) b)=hObs p (pair (pair a t) b) :=
    det_relabel_equal p p0 _ _
      ⟨fun z=>((z.1.2,z.1.1.2),z.2),rfl⟩
      ⟨fun z=>(((f z.1.1,z.1.2),z.1.1),z.2),by funext z; simp [pair,decodes]⟩
  unfold FranklV22YZReceiptFuture.cond
  rw [X,Y]

noncomputable def conditionalTC {K : Type*} [Fintype K] [DecidableEq K] {D : Type*} [Fintype D] [DecidableEq D]
    (p : Ω→ℝ) (x : Ω→K→D) (r : Ω→R) :=
  (∑ j,hc p (fun z=>x z j) r)-hc p x r

theorem conditional_TC_append (p : Ω→ℝ) (p0 : ∀ z,0≤p z)
    (a : Ω→J→A) (b : Ω→J→B) (r : Ω→R) :
    conditionalTC p (fun z j=>(a z j,b z j)) r-conditionalTC p a r =
      (∑ j,hc p (fun z=>b z j) (pair r (fun z=>a z j)))-hc p b (pair r a) := by
  let combine := fun z j=>(a z j,b z j)
  have H : hc p combine r=hc p (pair a b) r := by
    unfold FranklV22YZReceiptFuture.cond
    have X : hObs p (pair r combine)=hObs p (pair r (pair a b)) :=
      det_relabel_equal p p0 _ _
        ⟨fun z=>(z.1,(fun j=>(z.2 j).1,fun j=>(z.2 j).2)),rfl⟩
        ⟨fun z=>(z.1,fun j=>(z.2.1 j,z.2.2 j)),rfl⟩
    rw [X]
  change conditionalTC p combine r-conditionalTC p a r=_
  unfold conditionalTC
  rw [H,conditional_entropy_pair_chain p p0 a b r]
  have A (j : J) : hc p (fun z=>combine z j) r =
      hc p (fun z=>a z j) r+hc p (fun z=>b z j) (pair r (fun z=>a z j)) :=
    conditional_entropy_pair_chain p p0 _ _ _
  simp_rw [A,sum_add_distrib]
  ring

/-- Literal S4/32723b4061349a80 J_pre,i increment with direct encoding of
A_{i+1} by (A_i,B). The prefix receipt R_i is determined by every own
predecessor, hence also by the full predecessor. -/
theorem actual_Jpre_entropy_identity [Nonempty J]
    (p : Ω→ℝ) (p0 : ∀ z,0≤p z) (a : Ω→J→A) (b : Ω→J→B)
    (r : Ω→R) (t : Ω→T) (f : J→A→R)
    (D : ∀ j z,r z=f j (a z j)) :
    conditionalTC p (fun z j=>(a z j,b z j)) (pair r t)-
      conditionalTC p a (pair r t) =
      (∑ j,(hc p (fun z=>b z j) (pair (fun z=>a z j) t)-
        hc p (fun z=>b z j) (pair a t)))+conditionalTC p b (pair a t) := by
  rw [conditional_TC_append p p0 a b (pair r t)]
  have own (j : J) : hc p (fun z=>b z j) (pair (pair r t) (fun z=>a z j)) =
      hc p (fun z=>b z j) (pair (fun z=>a z j) t) :=
    conditional_entropy_redundant_prefix p p0 _ _ _ _ (f j) (D j)
  let j₀ : J := Classical.choice inferInstance
  have all : hc p b (pair (pair r t) a)=hc p b (pair a t) :=
    conditional_entropy_redundant_prefix p p0 a b r t (fun a=>f j₀ (a j₀)) (D j₀)
  simp_rw [own,all,conditionalTC,sum_sub_distrib]
  abel

end FranklV22YZExteriorS4JPre
#print axioms FranklV22YZExteriorS4JPre.actual_Jpre_entropy_identity
