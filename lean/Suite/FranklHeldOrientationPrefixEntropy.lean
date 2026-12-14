import Suite.FranklV22YZExteriorHistoricalPhysicalSeedChain

namespace FranklHeldOrientationPrefixEntropy
open Finset FranklV22YZReceiptFuture
open Classical
local notation "hc" => FranklV22YZReceiptFuture.cond
noncomputable section
variable {Ω A B : Type*} [Fintype Ω] [Fintype A] [Fintype B]
  [DecidableEq A] [DecidableEq B]

theorem prefix_entropy_telescopes (p : Ω→ℝ) (p0 : ∀ z,0≤p z)
    (p1 : ∑ z,p z=1) (n : ℕ) (K : ℕ→Ω→A) (k : ℕ→Ω→B)
    (E : ∀ i<n,∃ f : A×B→A,K (i+1)=f ∘ pair (K i) (k i))
    (D : ∀ i<n,∃ f : A→A×B,pair (K i) (k i)=f ∘ K (i+1))
    (Kempty : ∃ a,∀ z,K 0 z=a) :
    (∑ i∈range n,hc p (k i) (K i))=hObs p (K n) := by
  have F (i : ℕ) (hi : i<n) : hc p (k i) (K i)=hObs p (K (i+1))-hObs p (K i) := by
    unfold FranklV22YZReceiptFuture.cond
    rw [det_relabel_equal p p0 _ _ (E i hi) (D i hi)]
  have S : (∑ i∈range n,hc p (k i) (K i))=
      (∑ i∈range n,(hObs p (K (i+1))-hObs p (K i))) :=
    sum_congr rfl (fun i hi=>F i (mem_range.mp hi))
  have T (m : ℕ) : (∑ i∈range m,(hObs p (K (i+1))-hObs p (K i))) =
      hObs p (K m)-hObs p (K 0) := by
    induction m with
    | zero => simp
    | succ m IH => rw [sum_range_succ,IH]; ring
  obtain ⟨a,Ha⟩ := Kempty
  have R0 : hObs p (K 0)=0 := by
    have T : hObs p (K 0)=hObs p (fun _ : Ω=>()) :=
      det_relabel_equal p p0 _ _ ⟨fun _=>(),rfl⟩ ⟨fun _=>a,funext Ha⟩
    rw [T]
    unfold hObs FranklV22YZEndpointGibbs.H FranklV22YZEndpointGibbs.E FranklV22YZEndpointGibbs.push
    simp [p1]
  rw [S,T,R0,sub_zero]

open FranklV22YZExteriorHistoricalSeed FranklV22YZLateS30LiteralPrefix FranklV22YZExteriorActualPhysicalMarkedReceipt
variable {L : Type*} [Fintype L]

theorem actual_retained_count_prefix_entropy {M N j : ℕ} (p : L→ℝ)
    (p0 : ∀ a,0≤p a) (p1 : ∑ a,p a=1) (d : L×L)
    (H : L→Fin M→Bool) (X : L→Fin N→Bool) :
    let w := retainedSourceAndReturns p d H X j
    let K := historicalHighCountPrefix (j:=j) H
    let k := historicalHighCountAt (j:=j) H
    (∑ i∈range M,hc w (k i) (K i))=hObs w (K M) := by
  dsimp only
  let w := retainedSourceAndReturns p d H X j
  let K := historicalHighCountPrefix (j:=j) H
  let k := historicalHighCountAt (j:=j) H
  have W := retained_original_and_returns_normalized p p0 p1 d H X j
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
  exact prefix_entropy_telescopes w W.1 W.2 M K k E D
    ⟨fun _=>none,fun _=>by funext l; simp [K,historicalHighCountPrefix]⟩

end
end FranklHeldOrientationPrefixEntropy
#print axioms FranklHeldOrientationPrefixEntropy.prefix_entropy_telescopes
#print axioms FranklHeldOrientationPrefixEntropy.actual_retained_count_prefix_entropy

