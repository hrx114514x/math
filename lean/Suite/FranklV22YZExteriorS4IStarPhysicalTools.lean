import Suite.FranklV22YZExteriorS4JPreAllocationPhysical
import Suite.FranklV22YZExteriorS4IStarBudget

namespace FranklV22YZExteriorS4IStar
open Finset FranklV22YZReceiptFuture FranklV22YZEndpointGibbs
open FranklV22YZExteriorActualReturnExchangeability
open FranklV22YZExteriorActualPhysicalMarkedReceipt FranklV22YZExteriorS4JPre
open FranklV22YZLateS30LiteralPrefix
open FranklV22YZEndpointSharpActual (AB U)
open scoped BigOperators
open Classical
local notation "hc" => FranklV22YZReceiptFuture.cond
variable {A : Type*} [Fintype A]

abbrev ArmPrefix (M N : ℕ) := (Fin M→Bool) × (Fin N→Option Bool)
abbrev PairPrefix (M N : ℕ) := ArmPrefix M N × ArmPrefix M N
abbrev ReceiptPrefix (M N : ℕ) := (Fin M→Fin 3) × (Fin N→Option Bool)

def sitePrefix {N : ℕ} (i : ℕ) (v : Fin N→Bool) : Fin N→Option Bool :=
  fun k=>if k.val < i then some (v k) else none

def receivedPrefix {M N : ℕ} (H : A→Fin M→Bool) (X : A→Fin N→Bool)
    (i : ℕ) (z : CompatibleReturns H X) : ReceiptPrefix M N :=
  (z.val.1.1,sitePrefix i z.val.1.2)

def armPrefix {M N : ℕ} (H : A→Fin M→Bool) (X : A→Fin N→Bool)
    (i : ℕ) (a : A) : ArmPrefix M N :=
  (H a,sitePrefix i (X a))

def returnedPrefixes {M N : ℕ} (H : A→Fin M→Bool) (X : A→Fin N→Bool)
    (i : ℕ) (z : CompatibleReturns H X) (j : Fin 3) : PairPrefix M N :=
  (armPrefix H X i (z.val.2 j).1,armPrefix H X i (z.val.2 j).2)

def pairAt {M N : ℕ} (H : A→Fin M→Bool) (X : A→Fin N→Bool)
    (i : ℕ) (z : CompatibleReturns H X) (j : Fin 3) : AB :=
  if h : i < N then (X (z.val.2 j).1 ⟨i,h⟩,X (z.val.2 j).2 ⟨i,h⟩) else (false,false)

def unionAt {M N : ℕ} (H : A→Fin M→Bool) (X : A→Fin N→Bool)
    (i : ℕ) (z : CompatibleReturns H X) : Bool :=
  if h : i < N then z.val.1.2 ⟨i,h⟩ else false

def patch {N : ℕ} (i : ℕ) (v : Fin N→Option Bool) (b : Bool) : Fin N→Option Bool :=
  fun k=>if k.val=i then some b else v k

def truncatePrefix {N : ℕ} (i : ℕ) (v : Fin N→Option Bool) : Fin N→Option Bool :=
  fun k=>if k.val < i then v k else none

theorem patch_advance {N : ℕ} {i : ℕ} (I : i < N) (v : Fin N→Bool) :
    patch i (sitePrefix i v) (v ⟨i,I⟩)=sitePrefix (i+1) v := by
  funext k
  by_cases E : k.val=i
  · have K : k=(⟨i,I⟩ : Fin N) := Fin.ext E
    subst k
    simp [patch,sitePrefix]
  · have G : k.val < i+1 ↔ k.val < i := by omega
    simp [patch,sitePrefix,E,G]

theorem truncate_advance {N : ℕ} (i : ℕ) (v : Fin N→Bool) :
    truncatePrefix i (sitePrefix (i+1) v)=sitePrefix i v := by
  funext k
  by_cases K : k.val < i
  · simp [truncatePrefix,sitePrefix,K,show k.val < i+1 by omega]
  · simp [truncatePrefix,sitePrefix,K]

def prefixDecode {M N : ℕ} (z : PairPrefix M N) : ReceiptPrefix M N :=
  (countPrefix z.1.1 z.2.1,fun k=>
    match z.1.2 k,z.2.2 k with
    | some a,some b=>some (a || b)
    | _,_=>none)

theorem actual_receivedPrefix_decode {M N : ℕ} (H : A→Fin M→Bool) (X : A→Fin N→Bool)
    (i : ℕ) (j : Fin 3) :
    receivedPrefix H X i=prefixDecode ∘ (fun z=>returnedPrefixes H X i z j) := by
  funext z
  change (z.val.1.1,sitePrefix i z.val.1.2)=prefixDecode
    (armPrefix H X i (z.val.2 j).1,armPrefix H X i (z.val.2 j).2)
  rw [←z.property j]
  apply Prod.ext
  · rfl
  · funext k
    by_cases K : k.val < i <;> simp [prefixDecode,armPrefix,sitePrefix,finiteReceipt,K]

def permCompatible {M N : ℕ} (H : A→Fin M→Bool) (X : A→Fin N→Bool)
    (π : Equiv.Perm (Fin 3)) : CompatibleReturns H X ≃ CompatibleReturns H X where
  toFun z := ⟨permReceiptTuple π z.val,fun j=>z.property (π j)⟩
  invFun z := ⟨permReceiptTuple π.symm z.val,fun j=>z.property (π.symm j)⟩
  left_inv z := by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · funext j; simp [permReceiptTuple,permTuple]
  right_inv z := by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · funext j; simp [permReceiptTuple,permTuple]

theorem hObs_under_preserving_equiv {Ω D : Type*} [Fintype Ω] [Fintype D] [DecidableEq D]
    (p : Ω→ℝ) (e : Ω≃Ω) (Eq : ∀ z,p (e z)=p z) (x : Ω→D) :
    hObs p x=hObs p (x ∘ e) := by
  unfold hObs
  congr 1
  funext a
  unfold push
  rw [sum_filter,sum_filter,←Equiv.sum_comp e]
  apply sum_congr rfl
  intro z _
  simp [Eq,Function.comp_apply]

theorem cond_under_preserving_equiv {Ω D B : Type*} [Fintype Ω] [Fintype D] [Fintype B]
    [DecidableEq D] [DecidableEq B]
    (p : Ω→ℝ) (e : Ω≃Ω) (Eq : ∀ z,p (e z)=p z) (a : Ω→D) (b : Ω→B) :
    hc p b a=hc p (b ∘ e) (a ∘ e) := by
  unfold FranklV22YZReceiptFuture.cond
  have A := hObs_under_preserving_equiv p e Eq (pair a b)
  have B := hObs_under_preserving_equiv p e Eq a
  exact congrArg₂ (·-·) A B

theorem actual_own_union_entropy_exchange {M N : ℕ} (p : A→ℝ) (d : A×A)
    (H : A→Fin M→Bool) (X : A→Fin N→Bool) (i : ℕ) (j j0 : Fin 3) :
    hc (supportedReturnWeight p d H X) (unionAt H X i) (fun z=>returnedPrefixes H X i z j)=
      hc (supportedReturnWeight p d H X) (unionAt H X i) (fun z=>returnedPrefixes H X i z j0) := by
  let π : Equiv.Perm (Fin 3) := Equiv.swap j j0
  let e := permCompatible H X π
  have E (z : CompatibleReturns H X) :
      supportedReturnWeight p d H X (e z)=supportedReturnWeight p d H X z :=
    actual_triple_perm_law _ _ d π z.val
  rw [cond_under_preserving_equiv _ e E (fun z=>returnedPrefixes H X i z j) (unionAt H X i)]
  have J : π j=j0 := Equiv.swap_apply_left _ _
  change hc _ (unionAt H X i) (fun z=>returnedPrefixes H X i z (π j))=_
  rw [J]

end FranklV22YZExteriorS4IStar
#print axioms FranklV22YZExteriorS4IStar.actual_own_union_entropy_exchange
