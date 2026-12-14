import Suite.PPTV22SectionFiveMain
import Suite.PPTV23ClockMaps

namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators ComplexOrder
noncomputable section
local notation "J" => PPTChoi.choi
local notation "Mat" => fun A : Type => Matrix A A ℂ

/-- The existence theorem numbered “Four links” in product-zeros.tex,
also independently implied by the stronger rational construction
from the companion PPT-index/separation work. This is an exact index
statement, not a proof that the same witness has a constant fifth
power, nor a reconstruction of the original outer-map method. -/
theorem product_zeros_four_link_existence_from_stronger :
    ∃ K : Type,∃ f : Fintype K,∃ d : DecidableEq K,
    ∃ T : Mat K→ₗ[ℂ]Mat K,
      T 1=1 ∧ (∀ Z,(T Z).trace=Z.trace) ∧ RationalPPTLink (J T) ∧
      (∀ j : ℕ,0<j→(productSeparable (J (mapPower0 T j))↔5≤j)) := by
  obtain ⟨K,f,d,T,T1,Tr,_,P,W,_,_,_⟩:=
    exact_rational_bistochastic_PPT_index_near_depolarization 3 1 (by norm_num)
  letI := f
  letI := d
  refine ⟨K,f,d,T,T1,Tr,P,?_⟩
  intro j j0
  cases j with
  | zero => omega
  | succ n =>
    rw [mapPower0_succ,W]
    omega

theorem product_zeros_three_PPT_maps_composition_counterexample :
    ∃ K : Type,∃ f : Fintype K,∃ d : DecidableEq K,
    ∃ T : Mat K→ₗ[ℂ]Mat K,
      (∀ Z,(T Z).trace=Z.trace) ∧ RationalPPTLink (J T) ∧
      ¬productSeparable (J (mapPower0 T 3)) := by
  obtain ⟨K,f,d,T,_,Tr,P,W⟩:=product_zeros_four_link_existence_from_stronger
  letI := f
  letI := d
  refine ⟨K,f,d,T,Tr,P,?_⟩
  intro G
  exact (by decide : ¬(5:ℕ)≤3) ((W 3 (by decide)).mp G)

#print axioms product_zeros_four_link_existence_from_stronger
#print axioms product_zeros_three_PPT_maps_composition_counterexample
end
end LeanSuite.PPTSlot
