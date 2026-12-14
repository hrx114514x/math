import Suite.RankV10ActualPureSecondPeelingExists
import Suite.RankV10ActualPurePacketEffectiveCore
import Suite.RankV10OversizeSurplusOneCoreThree
import Suite.RankV10EdgeActualPurePacketPeel
open scoped Matrix InnerProductSpace ComplexOrder
namespace PPTRank
set_option maxHeartbeats 920000

/-- Saturation of the literal matched-row bound supplies the actual pure
packet and its product-free three-dimensional retained core. -/
theorem saturated_edge_has_actual_product_free_three_core_packet
    {A B E E' : Type}
    [NormedAddCommGroup A] [NormedSpace ℂ A] [FiniteDimensional ℂ A]
    [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup E'] [InnerProductSpace ℂ E'] [FiniteDimensional ℂ E']
    (C : A→ₗ[ℂ]B→ₗ[ℂ]E) (Cp : A→ₛₗ[starRingEnd ℂ] B→ₗ[ℂ]E')
    (g : CrossGram (fun a b => C a b) (fun a b => Cp a b))
    (fullA : ∀ a,(∀ b,C a b=0)→a=0) (fullB : ∀ b,(∀ a,C a b=0)→b=0)
    (nr : NoMatchedProductRow (fun a b => C a b) (fun a b => Cp a b))
    (d : ℕ) (hd : 1≤d) (dimE : Module.finrank ℂ E=Module.finrank ℂ B+d)
    (sat : Module.finrank ℂ A=3*d) :
    ∃ (U : Submodule ℂ A) (P : ActualPureSecondPeeling (C.comp U.subtype))
      (T : Submodule ℂ U) (S : Submodule ℂ E)
      (f : U→ₗ[ℂ]T) (D : T→ₗ[ℂ]P.retained→ₗ[ℂ]S) (t : Basis (Fin 3) ℂ T),
      Function.Surjective f ∧ (∀ u : U,∀ b : P.retained,(D (f u) b:E)=C u b) ∧
      (∀ a,(∀ b,D a b=0)→a=0) ∧ (∀ b,(∀ a,D a b=0)→b=0) ∧
      let X := actualGramMatrix (fun p : Fin 3×Fin (Module.finrank ℂ P.retained) =>
        D (t p.1) (Module.finBasis ℂ P.retained p.2))
      Module.finrank ℂ (LinearMap.range X.mulVecLin)=Module.finrank ℂ P.retained+1 ∧
      ∀ x : Fin 3→ℂ,∀ y : Fin (Module.finrank ℂ P.retained)→ℂ,
        (fun p : Fin 3×Fin (Module.finrank ℂ P.retained) => x p.1*y p.2)≠0 →
        (fun p : Fin 3×Fin (Module.finrank ℂ P.retained) => x p.1*y p.2) ∉ LinearMap.range X.mulVecLin := by
  classical
  obtain ⟨U,hU,hSu⟩ := row_exclusion_three_surplus_saturation_has_every_old_level (A:=A) (B:=B) (E:=E) (E':=E') C
    (fun a => Cp a) g fullA fullB nr d dimE sat 1 hd
  let F := C.comp U.subtype
  let Fp := Cp.comp U.subtype
  have gF : CrossGram (fun a b => F a b) (fun a b => Fp a b) := fun a a' b b' => g a a' b b'
  obtain ⟨P⟩ := actual_pure_second_peeling_packet_exists F (fun a b => Fp a b) gF
  obtain ⟨T,S,f,D,Dp,hf,hD,gD,hT,hQ,hTwo,hSpan,hPres,hS⟩ :=
    actual_effective_retained_core_of_pure_packet F Fp gF P
  have hsF : surplus F ⊤=1 := by
    change surplus (C.comp U.subtype) ⊤=1
    rwa [surplus_first_restriction_eq_of_map,Submodule.map_top,Submodule.range_subtype]
  rw [hsF] at hS
  have pres (V : Submodule ℂ T) : surplus C ((V.comap f).map U.subtype)=surplus D V :=
    (surplus_first_restriction_eq_of_map C U (V.comap f)).symm.trans (hPres V)
  let a := Module.finBasis ℂ T
  let b := Module.finBasis ℂ P.retained
  let X := actualGramMatrix (fun p : Fin (Module.finrank ℂ T)×Fin (Module.finrank ℂ P.retained) =>
    D (a p.1) (b p.2))
  have h3 := (oversize_old_surplus_one_effective_core_product_free_three
    (A:=A) (B:=B) (E:=E) (E':=E') (T:=T) (Q:=P.retained) (S:=S) (S':=E') C
    (fun a => Cp a) g fullA fullB nr d dimE U (by omega)
    f hf D (fun a => Dp a) gD hT hQ hSpan hS hTwo pres a b X rfl).1
  let t := Module.finBasisOfFinrankEq ℂ T h3
  let Y := actualGramMatrix (fun p : Fin 3×Fin (Module.finrank ℂ P.retained) =>
    D (t p.1) (b p.2))
  have free := (oversize_old_surplus_one_effective_core_product_free_three
    (A:=A) (B:=B) (E:=E) (E':=E') (T:=T) (Q:=P.retained) (S:=S) (S':=E') C
    (fun a => Cp a) g fullA fullB nr d dimE U (by omega)
    f hf D (fun a => Dp a) gD hT hQ hSpan hS hTwo pres t b Y rfl).2
  have hr : Module.finrank ℂ (LinearMap.range Y.mulVecLin)=Module.finrank ℂ P.retained+1 := by
    dsimp only [Y]
    rw [matrix_gram_range_finrank_eq_column_span,←gramSpan_top_eq_basis_rectangle_span D t b,
      hSpan,finrank_top,hS]
  exact ⟨U,P,T,S,f,D,t,hf,hD,hT,hQ,hr,free⟩

#print axioms saturated_edge_has_actual_product_free_three_core_packet
end PPTRank
