import Suite.FranklV22YZExteriorS4SourceInfo

namespace FranklV22YZExteriorS4IStar
open Finset FranklV22YZReceiptFuture FranklV22YZExteriorS4JPre
open FranklV22YZEndpointSharpActual FranklV22YZLateS30LiteralPrefix
open FranklV22YZExteriorLiteralConditionalCategory
open scoped BigOperators
open Classical
variable {A : Type*} [Fintype A]

private theorem tc_observation_recode
    {Ω J A R V : Type*} [Fintype Ω] [Fintype J] [Fintype A] [Fintype R] [Fintype V]
    [DecidableEq J] [DecidableEq A] [DecidableEq R] [DecidableEq V]
    (p : Ω→ℝ) (p0 : ∀ z,0≤p z) (x : Ω→J→A) (r : Ω→R) (v : Ω→V)
    (f : R→V) (g : V→R) (F : v=f∘r) (G : r=g∘v) :
    conditionalTC p x r=conditionalTC p x v := by
  unfold conditionalTC
  exact congrArg₂ (fun x y : ℝ=>x-y)
    (sum_congr rfl (fun j _=>conditionally_relabelled_entropy p p0 (fun z=>x z j) r v f g F G))
    (conditionally_relabelled_entropy p p0 x r v f g F G)

private theorem tc_coordinate_recode
    {Ω J A B R : Type*} [Fintype Ω] [Fintype J] [Fintype A] [Fintype B] [Fintype R]
    [DecidableEq J] [DecidableEq A] [DecidableEq B] [DecidableEq R]
    (p : Ω→ℝ) (p0 : ∀ z,0≤p z) (x : Ω→J→A) (y : Ω→J→B) (r : Ω→R)
    (f : J→A→B) (g : J→B→A) (F : ∀ j z,y z j=f j (x z j)) (G : ∀ j z,x z j=g j (y z j)) :
    conditionalTC p x r=conditionalTC p y r := by
  have E (j : J) : FranklV22YZReceiptFuture.cond p (fun z=>x z j) r=
      FranklV22YZReceiptFuture.cond p (fun z=>y z j) r := by
    unfold FranklV22YZReceiptFuture.cond
    rw [det_relabel_equal p p0 (pair r (fun z=>x z j)) (pair r (fun z=>y z j))
      ⟨fun z=>(z.1,f j z.2),by funext z; exact Prod.ext rfl (F j z)⟩
      ⟨fun z=>(z.1,g j z.2),by funext z; exact Prod.ext rfl (G j z)⟩]
  have Q : FranklV22YZReceiptFuture.cond p x r=FranklV22YZReceiptFuture.cond p y r := by
    unfold FranklV22YZReceiptFuture.cond
    rw [det_relabel_equal p p0 (pair r x) (pair r y)
      ⟨fun z=>(z.1,fun j=>f j (z.2 j)),by funext z; exact Prod.ext rfl (funext fun j=>F j z)⟩
      ⟨fun z=>(z.1,fun j=>g j (z.2 j)),by funext z; exact Prod.ext rfl (funext fun j=>G j z)⟩]
  unfold conditionalTC
  exact congrArg₂ (fun x y : ℝ=>x-y) (sum_congr rfl (fun j _=>E j)) Q

set_option maxHeartbeats 1200000 in
theorem actual_site_Jpre_exact_encoding {M N : ℕ}
    (p : A→ℝ) (p0 : ∀ a,0≤p a) (p1 : ∑ a,p a=1) (d : A×A)
    (H : A→Fin M→Bool) (X : A→Fin N→Bool) (i : ℕ) (I : i<N) :
    let w := supportedReturnWeight p d H X
    let a := returnedPrefixes H X
    let b := pairAt H X
    let r := receivedPrefix H X
    let t := unionAt H X
    conditionalTC w (a (i+1)) (r (i+1))-conditionalTC w (a i) (r (i+1)) =
    conditionalTC w (fun z j=>(a i z j,b i z j)) (pair (r i) (t i))-
      conditionalTC w (a i) (pair (r i) (t i)) := by
  dsimp only
  let w := supportedReturnWeight p d H X
  let a := returnedPrefixes H X
  let b := pairAt H X
  let r := receivedPrefix H X
  let t := unionAt H X
  have P0 : ∀ z,0≤w z := supported_return_weight_nonneg p p0 p1 d H X
  have RA (i : ℕ) (I : i<N) :
      ∃ f : ReceiptPrefix M N×Bool→ReceiptPrefix M N,r (i+1)=f ∘ pair (r i) (t i) := by
    refine ⟨fun v=>(v.1.1,patch i v.1.2 v.2),?_⟩
    funext z
    change (z.val.1.1,sitePrefix (i+1) z.val.1.2)=
      (z.val.1.1,patch i (sitePrefix i z.val.1.2) (t i z))
    rw [show t i z=z.val.1.2 ⟨i,I⟩ by simp [t,unionAt,I],patch_advance I]
  have RB (i : ℕ) (I : i<N) :
      ∃ g : ReceiptPrefix M N→ReceiptPrefix M N×Bool,pair (r i) (t i)=g ∘ r (i+1) := by
    refine ⟨fun y=>((y.1,truncatePrefix i y.2),(y.2 ⟨i,I⟩).getD false),?_⟩
    funext z
    simp [pair,r,t,receivedPrefix,unionAt,I,truncate_advance,sitePrefix]
  have PA (i : ℕ) (I : i<N) (j : Fin 3) :
      ∃ f : PairPrefix M N×AB→PairPrefix M N,
        (fun z=>a (i+1) z j)=f ∘ pair (fun z=>a i z j) (fun z=>b i z j) := by
    refine ⟨fun v=>((v.1.1.1,patch i v.1.1.2 v.2.1),(v.1.2.1,patch i v.1.2.2 v.2.2)),?_⟩
    funext z
    simp [a,b,pair,returnedPrefixes,armPrefix,pairAt,I,patch_advance I]
  have PB (i : ℕ) (I : i<N) (j : Fin 3) :
      ∃ g : PairPrefix M N→PairPrefix M N×AB,
        pair (fun z=>a i z j) (fun z=>b i z j)=g ∘ (fun z=>a (i+1) z j) := by
    refine ⟨fun v=>(((v.1.1,truncatePrefix i v.1.2),(v.2.1,truncatePrefix i v.2.2)),
      ((v.1.2 ⟨i,I⟩).getD false,(v.2.2 ⟨i,I⟩).getD false)),?_⟩
    funext z
    simp [a,b,pair,returnedPrefixes,armPrefix,pairAt,I,truncate_advance,sitePrefix]

  obtain ⟨f,RF⟩ := RA i I
  obtain ⟨g,RG⟩ := RB i I
  have Chron (x : CompatibleReturns H X→Fin 3→PairPrefix M N) :
      conditionalTC w x (r (i+1))=conditionalTC w x (pair (r i) (t i)) :=
    tc_observation_recode w P0 x (r (i+1)) (pair (r i) (t i)) g f RG RF
  have NA : conditionalTC w (a (i+1)) (pair (r i) (t i))=
      conditionalTC w (fun z j=>(a i z j,b i z j)) (pair (r i) (t i)) := by
    choose ff FF using PA i I
    choose gg GG using PB i I
    exact tc_coordinate_recode w P0 (a (i+1)) (fun z j=>(a i z j,b i z j)) (pair (r i) (t i))
      gg ff (fun j z=>congrFun (GG j) z) (fun j z=>congrFun (FF j) z)
  exact congrArg₂ (fun x y : ℝ=>x-y) ((Chron (a (i+1))).trans NA) (Chron (a i))

end FranklV22YZExteriorS4IStar
#print axioms FranklV22YZExteriorS4IStar.actual_site_Jpre_exact_encoding
