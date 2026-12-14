import Suite.PPTActivationComplexSinkRaw
import Suite.PPTActivationComplexIndexed
import Suite.PPTActivationOriginalComposer

namespace LeanSuite.PPTSlot
open PPTActivationRepresented (PPTChoiPositive)
open scoped Matrix ComplexOrder BigOperators
noncomputable section
set_option maxHeartbeats 1900000
local notation "J" => PPTChoi.choi

structure ActualPPTConstantIndex (n : ℕ) where
  K : Type
  [finite : Fintype K]
  [dec : DecidableEq K]
  T : Matrix K K ℂ→ₗ[ℂ]Matrix K K ℂ
  ppt : PPTChoiPositive (J T)
  trace_preserving : ∀ Z,(T Z).trace=Z.trace
  exact_positive_index : ∀ j : ℕ,0<j→(productSeparable (J (mapPower0 T j))↔n≤j)
  fixed : K
  constant_at_index : ∀ Z,mapPower0 T n Z=Z.trace•Matrix.stdBasisMatrix fixed fixed 1

attribute [instance] ActualPPTConstantIndex.finite ActualPPTConstantIndex.dec

/-- Index channel for a specified genuine nonseparable chain of
complex PPT maps. No rationality or PT-invariance assumption. -/
theorem actual_complex_nonseparable_chain_to_index {A B : Type}
    [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (m : ℕ) (X : Matrix (A×B) (A×B) ℂ)
    (chain : ActivationComplexPPTChain (m+1) A B X) (notsep : ¬productSeparable X) :
    Nonempty (ActualPPTConstantIndex (m+2)) := by
  obtain ⟨S⟩ := activation_nonseparable_chain_indexed chain notsep
  let H := S.H
  letI := S.instF
  letI := S.instD
  let C : ForwardChoi H := fun i j=>J (S.F i j)
  have zero (i j : Fin (m+2)) (b : j.val≠i.val+1) : C i j=0 := by
    dsimp [C]
    rw [S.support i j b,choi_linear_zero]
  have eq : (fun i j=>mapFromChoi (C i j))=S.F := by
    funext i j
    apply choi_injective_actual
    rw [choi_mapFromChoi]
  have Non : ¬productSeparable
      (J (dependentBlockPow H (fun i j=>mapFromChoi (C i j)) m 0 (Fin.last (m+1)))) := by
    have e := S.power
    simp only [Nat.add_sub_cancel] at e
    rw [eq,e,relabelChoi_productSeparable_iff]
    exact notsep
  obtain ⟨T,P,Tr,EB,q,Reset⟩:=actual_complex_constant_sink_from_raw_links H C S.cert zero S.nonzero Non
  refine ⟨⟨_,T,P,Tr,?_,q,?_⟩⟩
  · intro j h
    cases j with
    | zero => omega
    | succ k =>
      rw [mapPower0_succ,EB]
      omega
  · intro Z
    change mapPower0 T ((m+1)+1) Z=_
    rw [mapPower0_succ]
    exact Reset Z

end
end LeanSuite.PPTSlot

namespace PPTActivationEncoding
open LeanSuite.PPTSlot
open PPTActivationEffects PPTActivationFiniteGame
open scoped Matrix ComplexOrder BigOperators
noncomputable section
set_option maxHeartbeats 1000000
variable {A B X Y L M : Type}
  [Fintype A] [Fintype B] [Fintype X] [Fintype Y] [Fintype L] [Fintype M]
  [DecidableEq A] [DecidableEq B] [DecidableEq L] [DecidableEq M]
  [Nonempty A] [Nonempty B] [Nonempty X] [Nonempty Y] [Nonempty L] [Nonempty M]

/-- The original product-zeros composition principle: genuine central
resource, Naimark, original orthogonality generator, actual outer
maps, and the constant absorbing endpoint. -/
theorem product_zeros_original_composition_principle
    (m : ℕ) (R : Matrix (A×B) (A×B) ℂ) (rt : R.trace=1)
    (central : ActivationComplexPPTChain m A B R)
    (U : X→L→Matrix A A ℂ) (V : Y→M→Matrix B B ℂ)
    (u : ∀ x,POVM (U x)) (v : ∀ y,POVM (V y))
    (lose : ∀ f : X→L,∀ g : Y→M,∃ x y,weight R (U x (f x)) (V y (g y))=0) :
    Nonempty (ActualPPTConstantIndex (m+3)) := by
  obtain ⟨C,D,fC,fD,dC,dD,Z,H,N⟩:=original_perfect_game_adds_two_PPT_links m R rt central U V u v lose
  letI := fC
  letI := fD
  letI := dC
  letI := dD
  exact actual_complex_nonseparable_chain_to_index (m+1) Z H N

/-- The fixed original 6×10 perfect resource and its four actual links
produce exact index five with a constant fifth power. -/
theorem product_zeros_exact_five_from_original_four_links :
    Nonempty (ActualPPTConstantIndex 5) := by
  obtain ⟨C,D,fC,fD,dC,dD,Z,H,N⟩:=actual_origin_four_link_nonseparable_composition
  letI := fC
  letI := fD
  letI := dC
  letI := dD
  exact actual_complex_nonseparable_chain_to_index 3 Z H N

#print axioms LeanSuite.PPTSlot.actual_complex_nonseparable_chain_to_index
#print axioms product_zeros_original_composition_principle
#print axioms product_zeros_exact_five_from_original_four_links
end
end PPTActivationEncoding
