import Suite.FranklHeldOrientationPrefixEntropy
import Suite.FranklHeldOrientationSiteInformationTwo
import Suite.FranklHeldOrientationChronologicalLedger

namespace FranklHeldOrientationHistoricalCountTCLedgerTwo
open Real Finset Set FranklV22YZReceiptFuture FranklV22YZLateS30LiteralPrefix
open FranklV22YZExteriorHistoricalSeed FranklV22YZExteriorActualPhysicalMarkedReceipt
open FranklV22YZExteriorHeldReference FranklV22YZExteriorS4JPre
open FranklHeldOrientationPrefixEntropy FranklHeldOrientationSiteInformationTwo
open FranklHeldOrientationChronologicalLedger
open Classical
noncomputable section
local notation "hc" => FranklV22YZReceiptFuture.cond

set_option maxHeartbeats 3500000 in
theorem actual_two_returns_TC_first_branch {A : Type*} [Fintype A] {M N : ℕ}
    (p : A→ℝ) (p0 : ∀ a,0≤p a) (p1 : ∑ a,p a=1) (d : A×A)
    (H : A→Fin M→Bool) (X : A→Fin N→Bool)
    (df : (A×A)×(Fin 2→A×A))
    (rP : ∀ i,originalHighSitePresence p H i∈Ioo (0:ℝ) 1) :
    let w := retainedSourceAndReturns p d H X 2
    let U := fun z i=>retainedHighPoolBit (j:=2) H i z
    let V := actualSourceHighCount H ∘ Prod.fst
    ((∑ i : Fin M,hObs w (fun z=>U z i))-hObs w U) ≤
      (3/4:ℝ)*((∑ i : Fin M,hObs w (fun z=>V z i))-hObs w V) + conditionalTC w U V := by
  dsimp only
  let w := retainedSourceAndReturns p d H X 2
  let U := fun z i=>retainedHighPoolBit (j:=2) H i z
  let V := actualSourceHighCount H ∘ (Prod.fst : (A×A)×(Fin 2→A×A)→A×A)
  let K := historicalHighCountPrefix (j:=2) H
  let c := historicalHighCountAt (j:=2) H
  let u := historicalHighPoolAt (j:=2) H
  have W := retained_original_and_returns_normalized p p0 p1 d H X 2
  have GU (i : Fin M) : u i.val=(fun z=>U z i) := by
    funext z
    simp [u,U,historicalHighPoolAt,i.isLt]
  have GC (i : Fin M) : c i.val=(fun z=>V z i) := by
    funext z
    simp [c,V,historicalHighCountAt,actualSourceHighCount,i.isLt]
  have T (i : ℕ) (I : i<M) :
      hObs w (u i)-hc w (u i) (K i) ≤ (3/4:ℝ)*(hObs w (c i)-hc w (c i) (K i)) := by
    let ii : Fin M := ⟨i,I⟩
    let obs (a : A×A) := fun l : Fin M=>if l.val < i then some (countBit (H a.1 l) (H a.2 l)) else none
    have FK : K i = obs ∘ Prod.fst := rfl
    rw [FK,GU ii,GC ii]
    exact actual_two_return_site_information p p0 p1 d H X ii obs df (rP ii)
  have S := sum_le_sum (s:=range M) (fun i hi=>T i (mem_range.mp hi))
  simp only [←mul_sum,sum_sub_distrib] at S
  have KEntropy := actual_retained_count_prefix_entropy (j:=2) p p0 p1 d H X
  have UEntropy := actual_physical_high_seed_entropy_chain (j:=2) p p0 p1 d H X (by decide) df
  have TV : hObs w (K M)=hObs w V := by
    apply det_relabel_equal w W.1
    · refine ⟨fun y i=>(y i).getD 0,?_⟩
      funext z i
      simp [K,V,historicalHighCountPrefix,actualSourceHighCount,i.isLt]
    · refine ⟨fun y i=>some (y i),?_⟩
      funext z i
      simp [K,V,historicalHighCountPrefix,actualSourceHighCount,i.isLt]
  dsimp only at KEntropy UEntropy
  change (∑ i∈range M,hc w (c i) (K i))=hObs w (K M) at KEntropy
  change (∑ i∈range M,hc w (u i) (K i))≤hObs w U+conditionalTC w U (K M) at UEntropy
  rw [TV] at KEntropy
  rw [show conditionalTC w U (K M)=conditionalTC w U V from
    actual_historical_terminal_count_TC (j:=2) p p0 p1 d H X] at UEntropy
  rw [KEntropy] at S
  rw [←Fin.sum_univ_eq_sum_range (fun i : ℕ=>hObs w (u i)),
      ←Fin.sum_univ_eq_sum_range (fun i : ℕ=>hObs w (c i))] at S
  simp_rw [GU,GC] at S
  change (∑ i : Fin M,hObs w (fun z=>U z i))-hObs w U ≤
    (3/4:ℝ)*((∑ i : Fin M,hObs w (fun z=>V z i))-hObs w V)+conditionalTC w U V
  linarith only [S,UEntropy]

end
end FranklHeldOrientationHistoricalCountTCLedgerTwo
#print axioms FranklHeldOrientationHistoricalCountTCLedgerTwo.actual_two_returns_TC_first_branch

