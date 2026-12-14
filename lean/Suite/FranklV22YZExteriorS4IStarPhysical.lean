import Suite.FranklV22YZExteriorS4IStarPhysicalTools
import Suite.FranklV22YZExteriorS4IStarTerminalTC

namespace FranklV22YZExteriorS4IStar
open Finset FranklV22YZReceiptFuture FranklV22YZExteriorS4JPre
open FranklV22YZExteriorActualPhysicalMarkedReceipt
open FranklV22YZEndpointSharpActual (AB U)
open scoped BigOperators
open Classical
local notation "hc" => FranklV22YZReceiptFuture.cond
variable {A : Type*} [Fintype A]

set_option maxHeartbeats 1800000 in
theorem actual_physical_three_return_Istar_budget {M N : ℕ}
    (p : A→ℝ) (p0 : ∀ a,0≤p a) (p1 : ∑ a,p a=1) (d : A×A)
    (H : A→Fin M→Bool) (X : A→Fin N→Bool) (default : CompatibleReturns H X)
    (κ : ℕ→PairPrefix M N→ℝ) (K : ℝ) (K0 : 0≤K) (Cap : ∀ i<N,∀ q,κ i q≤K) :
    let w := supportedReturnWeight p d H X
    let a := returnedPrefixes H X
    let b := pairAt H X
    let r := receivedPrefix H X
    let t := unionAt H X
    let lam := (hObs w (r N)-hObs w (r 0))-∑ i∈range N,hc w (t i) (fun z=>a i z 0)
    let Γ := conditionalTC w (a 0) (r 0)
    let Jpre := ∑ i∈range N,(conditionalTC w (a (i+1)) (r (i+1))-conditionalTC w (a i) (r (i+1)))
    (∑ i∈range N,∑ j : Fin 3,coefficientD w (a i) (b i) default j (κ i))/3
      ≤ K*(2*lam-Γ-(1-1/3)*Jpre) := by
  dsimp only
  let w := supportedReturnWeight p d H X
  let a := returnedPrefixes H X
  let b := pairAt H X
  let r := receivedPrefix H X
  let t := unionAt H X
  have P0 := supported_return_weight_nonneg p p0 p1 d H X
  have P1 := supported_return_weight_total p p0 p1 d H X
  have Decode (i : ℕ) (_ : i<N) (j : Fin 3) :
      r i=prefixDecode ∘ (fun z=>a i z j) := actual_receivedPrefix_decode H X i j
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
  have Unity (i : ℕ) (I : i<N) (j : Fin 3) (z : CompatibleReturns H X) :
      U (b i z j)=t i z := by
    simp only [b,pairAt,t,unionAt,dif_pos I]
    exact congrFun (congrArg Prod.snd (z.property j)) ⟨i,I⟩
  have Terminal : conditionalTC w (a N) (r N)=0 := by
    have G (v : Fin N→Bool) : sitePrefix N v=(fun k=>some (v k)) := by
      funext k
      simp [sitePrefix,k.isLt]
    let obs := fun z : CompatibleReturns H X=>z.val.1
    let enc := fun r : (Fin M→Fin 3) × (Fin N→Bool)=>(r.1,fun k=>some (r.2 k))
    let dec := fun r : ReceiptPrefix M N=>(r.1,fun k=>(r.2 k).getD false)
    have E : r N=enc ∘ obs := by funext z; simp [r,obs,enc,receivedPrefix,G]
    have D : obs=dec ∘ r N := by funext z; simp [r,obs,dec,receivedPrefix,G]
    have R : conditionalTC w (a N) (r N)=conditionalTC w (a N) obs := by
      unfold conditionalTC
      simp_rw [conditionally_relabelled_entropy w P0 _ _ _ dec enc D E]
    rw [R]
    exact actual_terminal_TC_zero p p0 p1 d H X (fun z=>(armPrefix H X N z.1,armPrefix H X N z.2)) default
  have C := actual_S4_global_Istar_budget w P0 P1 N a b r t 0 default
    (fun _ _=>prefixDecode) Decode RA RB (fun i _ j=>actual_own_union_entropy_exchange p d H X i j 0)
    Terminal PA PB Unity κ K K0 Cap
  simpa only [Fintype.card_fin, Nat.cast_ofNat, show (3:ℝ)-1=2 by norm_num] using C

end FranklV22YZExteriorS4IStar
#print axioms FranklV22YZExteriorS4IStar.actual_physical_three_return_Istar_budget
