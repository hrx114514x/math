import Suite.FranklV22YZExteriorHistoricalPhysicalSeedChain
import Suite.FranklHeldOrientationChronologicalLedger

namespace FranklHeldOrientationUnionPrefix
open Finset FranklV22YZReceiptFuture FranklV22YZExteriorS4JPre FranklV22YZExteriorS4IStar
open FranklV22YZLateS30LiteralPrefix FranklV22YZExteriorS4ConditionalInfo
open FranklV22YZExteriorHeldReference FranklV22YZExteriorHistoricalSeed
open FranklV22YZExteriorActualPhysicalMarkedReceipt
open FranklV22YZExteriorLiteralReceiptPriceBudget
open FranklHeldOrientationChronologicalLedger
open Classical
open scoped BigOperators
noncomputable section
local notation "hc" => FranklV22YZReceiptFuture.cond
set_option maxHeartbeats 2500000

section General
variable {Ω A B C D : Type*} [Fintype Ω] [Fintype A] [Fintype B] [Fintype C] [Fintype D]
  [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq D]
theorem seed_entropy_chain_from_prefix (p : Ω→ℝ) (p0 : ∀ z,0≤p z) (p1 : ∑ z,p z=1)
    (d : Ω) (n : ℕ) (K : ℕ→Ω→A) (k : ℕ→Ω→B)
    (U : Ω→C) (u : ℕ→Ω→D)
    (E : ∀ i<n,∃ f : A×B→A,K (i+1)=f ∘ pair (K i) (k i))
    (Decode : ∀ i<n,∃ f : A→A×B,pair (K i) (k i)=f ∘ K (i+1))
    (Uread : ∀ i<n,∃ f : C→D,u i=f∘U)
    (Seed : ∀ i<n,hc p (u i) (pair (K i) (k i))=hc p (u i) (K n)) :
    (∑ i∈range n,hc p (u i) (K i))≤hc p U (K 0)+(∑ i∈range n,hc p (u i) (K n))-hc p U (K n) := by
  classical
  let gain := fun i=>hc p (k i) (K i)-hc p (k i) (pair (K i) U)
  have Site (i : ℕ) (I : i<n) : hc p (u i) (K i)-hc p (u i) (K n)≤gain i := by
    obtain ⟨f,F⟩ := Uread i I
    have C := conditional_entropy_of_refinement_le p p0 p1 (pair (K i) (u i)) (pair (K i) U)
      (fun z=>(z.1,f z.2)) (fun z=>Prod.ext rfl (congrFun F z)) d (k i)
    rw [←Seed i I,conditional_pair_information_swap p p0 (u i) (k i) (K i)]
    unfold gain
    linarith only [C]
  have S := sum_le_sum (s:=range n) (fun i I=>Site i (mem_range.mp I))
  rw [sum_sub_distrib] at S
  have G : (∑ i∈range n,gain i)=hc p U (K 0)-hc p U (K n) := by
    trans ∑ i∈range n,(hc p U (K i)-hc p U (K (i+1)))
    · apply sum_congr rfl
      intro i I
      unfold gain
      rw [conditional_pair_information_swap p p0 (k i) U (K i)]
      obtain ⟨f,F⟩ := E i (mem_range.mp I)
      obtain ⟨g,G⟩ := Decode i (mem_range.mp I)
      rw [conditionally_relabelled_entropy p p0 U (pair (K i) (k i)) (K (i+1)) f g F G]
    let f := fun i=>hc p U (K i)
    change (∑ i∈range n,(f i-f (i+1)))=f 0-f n
    clear Site S gain Seed E Decode Uread
    induction n with
    | zero=> simp
    | succ n ih=>rw [sum_range_succ,ih]; ring
  rw [G] at S
  linarith only [S]

theorem prefix_chain_entropy_difference (w : Ω→ℝ) (w0 : ∀ z,0≤w z)
    (n : ℕ) (K : ℕ→Ω→A) (k : ℕ→Ω→B)
    (E : ∀ i<n,∃ f : A×B→A,K (i+1)=f ∘ pair (K i) (k i))
    (D : ∀ i<n,∃ f : A→A×B,pair (K i) (k i)=f ∘ K (i+1)) :
    (∑ i∈range n,hc w (k i) (K i))=hObs w (K n)-hObs w (K 0) := by
  have F (i : ℕ) (hi : i<n) : hc w (k i) (K i)=hObs w (K (i+1))-hObs w (K i) := by
    unfold FranklV22YZReceiptFuture.cond
    rw [det_relabel_equal w w0 _ _ (E i hi) (D i hi)]
  have S : (∑ i∈range n,hc w (k i) (K i))=
      (∑ i∈range n,(hObs w (K (i+1))-hObs w (K i))) :=
    sum_congr rfl (fun i hi=>F i (mem_range.mp hi))
  have T (m : ℕ) : (∑ i∈range m,(hObs w (K (i+1))-hObs w (K i))) =
      hObs w (K m)-hObs w (K 0) := by
    induction m with
    | zero => simp
    | succ m IH => rw [sum_range_succ,IH]; ring
  rw [S,T]
end General

def sourceHighUnion {A : Type*} {M : ℕ} (H : A→Fin M→Bool) (a : A×A) : Fin M→Bool :=
  fun i=>decide (actualSourceHighCount H a i ≠ 0)

def sourceHighUnionCountPrefix {A : Type*} {M j : ℕ} (H : A→Fin M→Bool) (i : ℕ)
    (z : (A×A)×(Fin j→A×A)) : (Fin M→Bool)×(Fin M→Option (Fin 3)) :=
  (sourceHighUnion H z.1,historicalHighCountPrefix H i z)

theorem source_high_union_is_original_or {A : Type*} {M : ℕ} (H : A→Fin M→Bool)
    (a : A×A) (i : Fin M) : sourceHighUnion H a i=(H a.1 i || H a.2 i) := by
  unfold sourceHighUnion actualSourceHighCount countBit
  cases H a.1 i <;> cases H a.2 i <;> decide

theorem actual_union_conditioned_prefix {A : Type*} [Fintype A] {M N j : ℕ}
    (p : A→ℝ) (p0 : ∀ z,0≤p z) (p1 : ∑ z,p z=1) (d : A×A)
    (H : A→Fin M→Bool) (X : A→Fin N→Bool) (J : j≠0)
    (df : (A×A)×(Fin j→A×A)) :
    let w := retainedSourceAndReturns p d H X j
    let U := fun z i=>retainedHighPoolBit (j:=j) H i z
    let G := sourceHighUnion H ∘ Prod.fst
    let V := actualSourceHighCount H ∘ Prod.fst
    let L := sourceHighUnionCountPrefix (j:=j) H
    let k := historicalHighCountAt (j:=j) H
    let u := historicalHighPoolAt (j:=j) H
    (∑ i∈range M,hc w (k i) (L i)) = hObs w V-hObs w G ∧
    (∑ i∈range M,hc w (u i) (L i)) ≤ hc w U G+conditionalTC w U V := by
  dsimp only
  let w := retainedSourceAndReturns p d H X j
  let U := fun z i=>retainedHighPoolBit (j:=j) H i z
  let G := sourceHighUnion H ∘ (Prod.fst : (A×A)×(Fin j→A×A)→A×A)
  let V := actualSourceHighCount H ∘ (Prod.fst : (A×A)×(Fin j→A×A)→A×A)
  let L := sourceHighUnionCountPrefix (j:=j) H
  let k := historicalHighCountAt (j:=j) H
  let u := historicalHighPoolAt (j:=j) H
  let R := (Fin M→Bool)×(Fin M→Option (Fin 3))
  have W := retained_original_and_returns_normalized p p0 p1 d H X j
  have E (i) (I : i<M) : ∃ f : R×Fin 3→R,L (i+1)=f ∘ pair (L i) (k i) := by
    refine ⟨fun z=>(z.1.1,fun l=>if l.val=i then some z.2 else z.1.2 l),?_⟩
    funext z
    apply Prod.ext
    · rfl
    · funext l
      by_cases E : l.val=i
      · have Q : l=(⟨i,I⟩ : Fin M) := Fin.ext E
        subst l
        simp [L,k,pair,sourceHighUnionCountPrefix,historicalHighCountAt,historicalHighCountPrefix,I]
      · have Q : (l.val < i+1)=(l.val < i) := propext (by omega)
        simp [L,pair,sourceHighUnionCountPrefix,historicalHighCountPrefix,E,Q]
  have D (i) (I : i<M) : ∃ f : R→R×Fin 3,pair (L i) (k i)=f ∘ L (i+1) := by
    refine ⟨fun z=>((z.1,fun l=>if l.val < i then z.2 l else none),(z.2 ⟨i,I⟩).getD 0),?_⟩
    funext z
    apply Prod.ext
    · apply Prod.ext
      · rfl
      · funext l
        by_cases E : l.val < i
        · have Q : l.val < i+1 := by omega
          simp [pair,L,sourceHighUnionCountPrefix,historicalHighCountPrefix,E,Q]
        · simp [pair,L,sourceHighUnionCountPrefix,historicalHighCountPrefix,E]
    · simp [pair,L,k,sourceHighUnionCountPrefix,historicalHighCountPrefix,historicalHighCountAt,I]
  let g0 : R→(Fin M→Bool) := Prod.fst
  let r0 (g : Fin M→Bool) : R := (g,fun _=>none)
  have G0 : G=g0 ∘ L 0 := rfl
  have L0 : L 0=r0 ∘ G := by
    funext z
    apply Prod.ext
    · rfl
    · funext i
      simp [L,r0,sourceHighUnionCountPrefix,historicalHighCountPrefix]
  let vM (z : R) : Fin M→Fin 3 := fun i=>(z.2 i).getD 0
  let rM (v : Fin M→Fin 3) : R := (fun i=>decide (v i≠0),fun i=>some (v i))
  have VM : V=vM ∘ L M := by
    funext z i
    simp [L,V,vM,sourceHighUnionCountPrefix,historicalHighCountPrefix,actualSourceHighCount,i.isLt]
  have LM : L M=rM ∘ V := by
    funext z
    apply Prod.ext
    · rfl
    · funext i
      simp [L,V,rM,sourceHighUnionCountPrefix,historicalHighCountPrefix,actualSourceHighCount,i.isLt]
  have LB := prefix_chain_entropy_difference w W.1 M L k E D
  rw [det_relabel_equal w W.1 _ _ ⟨vM,VM⟩ ⟨rM,LM⟩,
    det_relabel_equal w W.1 _ _ ⟨g0,G0⟩ ⟨r0,L0⟩] at LB
  refine ⟨LB,?_⟩
  have Seed (i) (I : i<M) : hc w (u i) (pair (L i) (k i))=hc w (u i) (L M) := by
    let left (a : A×A) : R×Fin 3 :=
      ((sourceHighUnion H a,fun l=>if l.val < i then some (countBit (H a.1 l) (H a.2 l)) else none),
        countBit (H a.1 ⟨i,I⟩) (H a.2 ⟨i,I⟩))
    let right (a : A×A) : R := (sourceHighUnion H a,fun l=>if l.val < M
      then some (countBit (H a.1 l) (H a.2 l)) else none)
    have P : u i=retainedHighPoolBit H ⟨i,I⟩ := by funext z; simp [u,historicalHighPoolAt,I]
    have Q : pair (L i) (k i)=left ∘ Prod.fst := by
      funext z
      apply Prod.ext
      · rfl
      · simp [pair,k,historicalHighCountAt,left,I]
    have RR : L M=right ∘ Prod.fst := rfl
    rw [P,Q,RR]
    have AA := actual_recovered_count_pool_entropy p p0 p1 d H X j J ⟨i,I⟩ left Prod.snd (fun _=>rfl) df
    have BB := actual_recovered_count_pool_entropy p p0 p1 d H X j J ⟨i,I⟩ right
      (fun y=>(y.2 ⟨i,I⟩).getD 0) (fun z=>by simp [right,I]) df
    exact AA.trans BB.symm
  have T := seed_entropy_chain_from_prefix w W.1 W.2 df M L k U u E D
    (fun i I=>⟨fun z=>z ⟨i,I⟩,by funext z; simp [u,U,historicalHighPoolAt,I]⟩) Seed
  have Rel (Y : ((A×A)×(Fin j→A×A))→Bool) : hc w Y (L M)=hc w Y V :=
    conditionally_relabelled_entropy w W.1 Y (L M) V vM rM VM LM
  have B : (∑ i∈range M,hc w (u i) (L M))=∑ i : Fin M,hc w (fun z=>U z i) V := by
    rw [←Fin.sum_univ_eq_sum_range]
    apply sum_congr rfl
    intro i _
    have F : u i.val=(fun z=>U z i) := by funext z; simp [U,u,historicalHighPoolAt,i.isLt]
    rw [F, Rel]
  rw [B,conditionally_relabelled_entropy w W.1 U (L M) V vM rM VM LM,
    conditionally_relabelled_entropy w W.1 U (L 0) G g0 r0 G0 L0] at T
  unfold conditionalTC
  linarith only [T]


end
end FranklHeldOrientationUnionPrefix

#print axioms FranklHeldOrientationUnionPrefix.actual_union_conditioned_prefix
