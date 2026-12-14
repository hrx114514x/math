import Suite.RankV10ActualPurePacketExternalCount
import Suite.RankV10ActualPurePacketEffectiveCore
import Suite.RankV10ActualSurplusTwoCoreCompression
import Suite.RankV10OriginalThreeDTerminal
namespace PPTRank
open scoped InnerProductSpace Matrix
set_option maxHeartbeats 4000000

/-- Source Stop(2), now with its literal retained pure decomposition,
actual effective first rank, and the sharp core descent supplied.
Only the preceding Stop(1) of the same argument is an input. -/
theorem row_exclusion_actual_sharp_surplus_two_stop_from_stop_one
    {A B E E' : Type}
    [NormedAddCommGroup A] [NormedSpace ℂ A] [FiniteDimensional ℂ A]
    [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup E'] [InnerProductSpace ℂ E'] [FiniteDimensional ℂ E']
    (C : A→ₗ[ℂ] B→ₗ[ℂ] E) (Cp : A→ₛₗ[starRingEnd ℂ] B→ₗ[ℂ] E')
    (g : CrossGram (fun a b => C a b) (fun a b => Cp a b))
    (fullA : ∀ a,(∀ b,C a b=0)→a=0) (fullB : ∀ b,(∀ a,C a b=0)→b=0)
    (noRows : NoMatchedProductRow (fun a b => C a b) (fun a b => Cp a b))
    (d : ℕ) (dimE : Module.finrank ℂ E=Module.finrank ℂ B+d)
    (stop : ∀ W : Submodule ℂ A,surplus C W≤1→Module.finrank ℂ W≤d)
    (U : Submodule ℂ A) (hU : surplus C U=2) :
    Module.finrank ℂ U≤d+2 := by
  classical
  by_cases small : Module.finrank ℂ U≤d+2
  · exact small
  let C₀ := C.comp U.subtype
  let Cp₀ := Cp.comp U.subtype
  have g₀ : CrossGram (fun a b => C₀ a b) (fun a b => Cp₀ a b) := fun a v b y => g a v b y
  obtain ⟨P⟩ := actual_pure_second_peeling_packet_exists C₀ (fun a b => Cp₀ a b) g₀
  obtain ⟨T,S,f,D,Dp,hf,hD,gD,hT,hB,hSecond,hSpan,hPres,hd⟩ :=
    actual_effective_retained_core_of_pure_packet C₀ Cp₀ g₀ P
  have hCore (u : U) (hu : f u=0) (y : P.retained) : C u y=0 := by
    have H := hD u y
    rw [hu,map_zero,LinearMap.zero_apply,Submodule.coe_zero] at H
    exact H.symm
  have hCount : Module.finrank ℂ U+surplus C U≤Module.finrank ℂ T+d :=
    actual_pure_packet_counts_external_core_dimension (E':=E') C (fun a => Cp a)
    g fullA fullB noRows U P f hf hCore d dimE
  have hLarge : 5≤Module.finrank ℂ T := by omega
  have hEq : surplus C₀ ⊤=surplus C U := by
    have H := surplus_first_restriction_eq_of_map C U ⊤
    rw [Submodule.map_top,Submodule.range_subtype] at H
    exact H
  exact literal_surplus_two_sharp_stop_from_large_retained_core
    C D Dp gD U f hf d stop
    (fun V => (surplus_first_restriction_eq_of_map C U (V.comap f)).symm.trans (hPres V))
    hT hB hLarge (Module.finBasis ℂ T) (Module.finBasis ℂ P.retained) hSpan
    (by rw [hd,hEq,hU]) hSecond

/-- The sharp source bound, with the single precise remaining
surplus-at-most-one stopping assertion exposed. -/
theorem literal_three_d_sub_two_of_surplus_one_stop
    {A B E E' : Type}
    [NormedAddCommGroup A] [NormedSpace ℂ A] [FiniteDimensional ℂ A]
    [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup E'] [InnerProductSpace ℂ E'] [FiniteDimensional ℂ E']
    (C : A→ₗ[ℂ] B→ₗ[ℂ] E) (Cp : A→ₛₗ[starRingEnd ℂ] B→ₗ[ℂ] E')
    (g : CrossGram (fun a b => C a b) (fun a b => Cp a b))
    (fullA : ∀ a,(∀ b,C a b=0)→a=0) (fullB : ∀ b,(∀ a,C a b=0)→b=0)
    (noRows : NoMatchedProductRow (fun a b => C a b) (fun a b => Cp a b))
    (d : ℕ) (hD : 2≤d) (dimE : Module.finrank ℂ E=Module.finrank ℂ B+d)
    (hSurp : surplus C ⊤=d)
    (stop : ∀ W : Submodule ℂ A,surplus C W≤1→Module.finrank ℂ W≤d) :
    Module.finrank ℂ A≤3*d-2 := by
  let P (m s : ℕ) : Prop := ∃ U : Submodule ℂ A,Module.finrank ℂ U=m ∧ surplus C U=s
  have hRoot : P (Module.finrank ℂ A) d := ⟨⊤,finrank_top ℂ A,hSurp⟩
  have hStop01 (m s : ℕ) (hP : P m s) (hs : s≤1) : m≤d := by
    obtain ⟨U,rfl,rfl⟩ := hP
    exact stop U hs
  have hStop2 (m : ℕ) (hP : P m 2) : m≤d+2 := by
    obtain ⟨U,rfl,hs⟩ := hP
    exact row_exclusion_actual_sharp_surplus_two_stop_from_stop_one
      C Cp g fullA fullB noRows d dimE stop U hs
  have step (m s : ℕ) (hP : P m s) (hs : 0<s) : ∃ m' s',P m' s' ∧ CompressionStep m s m' s' := by
    obtain ⟨U,rfl,rfl⟩ := hP
    obtain ⟨V,_,hV⟩ := actual_positive_surplus_step_on_first_subspace C _ g U hs
    exact ⟨_,_,⟨V,rfl,rfl⟩,hV⟩
  exact sharp_three_d_bound hRoot hD hStop01 hStop2 step

#print axioms row_exclusion_actual_sharp_surplus_two_stop_from_stop_one
#print axioms literal_three_d_sub_two_of_surplus_one_stop
end PPTRank
