import Suite.FranklV22YZExteriorHistoricalEntropyChain
import Suite.FranklV22YZExteriorHistoricalCountSufficiency

namespace FranklV22YZExteriorHistoricalSeed
open Finset FranklV22YZLateS30LiteralPrefix FranklV22YZReceiptFuture FranklV22YZExteriorS4JPre
open scoped BigOperators
open Classical
local notation "hc" => FranklV22YZReceiptFuture.cond
variable {A : Type*} [Fintype A]

def historicalHighCountAt {M j : ℕ} (H : A→Fin M→Bool) (i : ℕ)
    (z : (A×A)×(Fin j→A×A)) : Fin 3 :=
  if hi : i < M then countBit (H z.1.1 ⟨i,hi⟩) (H z.1.2 ⟨i,hi⟩) else 0

def historicalHighCountPrefix {M j : ℕ} (H : A→Fin M→Bool) (i : ℕ)
    (z : (A×A)×(Fin j→A×A)) : Fin M→Option (Fin 3) :=
  fun k=>if k.val < i then some (countBit (H z.1.1 k) (H z.1.2 k)) else none

def historicalHighPoolAt {M j : ℕ} (H : A→Fin M→Bool) (i : ℕ)
    (z : (A×A)×(Fin j→A×A)) : Bool :=
  if hi : i < M then retainedHighPoolBit H ⟨i,hi⟩ z else false

set_option maxHeartbeats 1400000 in
theorem actual_physical_high_seed_entropy_chain {M N j : ℕ} (p : A→ℝ)
    (p0 : ∀ a,0≤p a) (p1 : ∑ a,p a=1) (d : A×A)
    (H : A→Fin M→Bool) (X : A→Fin N→Bool) (J : j≠0)
    (d0 : (A×A)×(Fin j→A×A)) :
    let w := retainedSourceAndReturns p d H X j
    let u := historicalHighPoolAt (j:=j) H
    let K := historicalHighCountPrefix (j:=j) H
    let U := fun z i=>retainedHighPoolBit (j:=j) H i z
    (∑ i∈range M,hc w (u i) (K i)) ≤ hObs w U + conditionalTC w U (K M) := by
  dsimp only
  let w := retainedSourceAndReturns p d H X j
  let K := historicalHighCountPrefix (j:=j) H
  let k := historicalHighCountAt (j:=j) H
  let u := historicalHighPoolAt (j:=j) H
  let U := fun z i=>retainedHighPoolBit (j:=j) H i z
  have W : (∀ z,0≤w z) ∧ ∑ z,w z=1 := retained_original_and_returns_normalized p p0 p1 d H X j
  have E (i) (I : i < M) : ∃ f : (Fin M→Option (Fin 3))×Fin 3→(Fin M→Option (Fin 3)),
      K (i+1)=f ∘ pair (K i) (k i) := by
    refine ⟨fun z l=>if l.val=i then some z.2 else z.1 l,?_⟩
    funext z l
    by_cases L : l.val=i
    · have Z : l=(⟨i,I⟩ : Fin M) := Fin.ext L
      subst l
      simp [K,k,pair,historicalHighCountAt,historicalHighCountPrefix,I]
    · have Z : (l.val < i+1)=(l.val < i) := propext (by omega)
      simp [K,pair,historicalHighCountPrefix,L,Z]
  have D (i) (I : i < M) : ∃ f : (Fin M→Option (Fin 3))→(Fin M→Option (Fin 3))×Fin 3,
      pair (K i) (k i)=f ∘ K (i+1) := by
    refine ⟨fun z=>(fun l=>if l.val < i then z l else none,(z ⟨i,I⟩).getD 0),?_⟩
    funext z
    apply Prod.ext
    · funext l
      by_cases L : l.val < i
      · have Z : l.val < i+1 := by omega
        simp [pair,K,historicalHighCountPrefix,L,Z]
      · simp [pair,K,historicalHighCountPrefix,L]
    · simp [pair,K,k,historicalHighCountPrefix,historicalHighCountAt,I]
  have Seed (i) (I : i < M) : hc w (u i) (pair (K i) (k i))=hc w (u i) (K M) := by
    let left := fun z : A×A=>(fun l : Fin M=>if l.val < i then some (countBit (H z.1 l) (H z.2 l)) else none,
      countBit (H z.1 ⟨i,I⟩) (H z.2 ⟨i,I⟩))
    let right := fun z : A×A=>fun l : Fin M=>if l.val < M then some (countBit (H z.1 l) (H z.2 l)) else none
    have P : u i=retainedHighPoolBit H ⟨i,I⟩ := by funext z; simp [u,historicalHighPoolAt,I]
    have Q : pair (K i) (k i)=left ∘ Prod.fst := by
      funext z
      apply Prod.ext
      · rfl
      · simp [pair,k,historicalHighCountAt,left,I]
    have R : K M=right ∘ Prod.fst := rfl
    rw [P,Q,R]
    have L := actual_recovered_count_pool_entropy p p0 p1 d H X j J ⟨i,I⟩ left Prod.snd (fun _=>rfl) d0
    have RR := actual_recovered_count_pool_entropy p p0 p1 d H X j J ⟨i,I⟩ right
      (fun y=>(y ⟨i,I⟩).getD 0) (fun z=>by simp [right,I]) d0
    exact L.trans RR.symm
  have T := actual_held_seed_entropy_chain w W.1 W.2 d0 M K k U u E D
    (fun i I=>⟨fun z=>z ⟨i,I⟩,by funext z; simp [u,U,historicalHighPoolAt,I]⟩)
    ⟨fun _=>none,fun _=>by funext l; simp [K,historicalHighCountPrefix]⟩ Seed
  have B : (∑ i∈range M,hc w (u i) (K M))=∑ i : Fin M,hc w (fun z=>U z i) (K M) := by
    rw [←Fin.sum_univ_eq_sum_range]
    apply sum_congr rfl
    intro i _
    have F : u i.val=(fun z=>U z i) := by funext z; simp [U,u,historicalHighPoolAt,i.isLt]
    rw [F]
  rw [B] at T
  unfold conditionalTC
  linarith only [T]

end FranklV22YZExteriorHistoricalSeed
#print axioms FranklV22YZExteriorHistoricalSeed.actual_physical_high_seed_entropy_chain
