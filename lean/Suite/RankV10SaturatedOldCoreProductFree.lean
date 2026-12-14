import Suite.RankV10LiteralEdgeBoundBase
import Suite.RankV10OriginalThreeD
import Suite.RankV10OriginalThreeDSaturation
import Suite.RankV10ProductFreeRankOne
import Suite.RankV10ExactProductDeletionBudget
open scoped Matrix InnerProductSpace ComplexOrder BigOperators
namespace PPTRank
set_option maxHeartbeats 5500000

/-- A genuine old complementary split with disjoint Gram ranges has
additive surplus under every later first restriction. -/
theorem actual_surplus_adds_in_disjoint_second_split
    {A B E E' : Type}
    [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B] [FiniteDimensional ℂ B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup E'] [InnerProductSpace ℂ E']
    (C : A →ₗ[ℂ] B →ₗ[ℂ] E) (Cp : A → B → E')
    (g : CrossGram (fun a b => C a b) Cp)
    (Q R : Submodule ℂ B) (hc : IsCompl Q R)
    (hd : Disjoint (gramSpan C ⊤ Q) (gramSpan C ⊤ R)) (W : Submodule ℂ A) :
    surplus C W=surplus ((LinearMap.domRestrict' Q).comp C) W+
      surplus ((LinearMap.domRestrict' R).comp C) W := by
  let D := (LinearMap.domRestrict' Q).comp C
  let F := (LinearMap.domRestrict' R).comp C
  have gD : CrossGram (fun a b => D a b) (fun a b => Cp a b) := fun a x b y => g a x b y
  have gF : CrossGram (fun a b => F a b) (fun a b => Cp a b) := fun a x b y => g a x b y
  have hD := local_rank_le_gram_rank (compressed_local_rank_bound_from_crossgram D _ gD) W
  have hF := local_rank_le_gram_rank (compressed_local_rank_bound_from_crossgram F _ gF) W
  obtain ⟨H₁,H₂⟩ := disjoint_second_split_actual_compressed_ranks_add C Q R hc hd W
  unfold surplus
  change _=(Module.finrank ℂ (gramSpan D W ⊤)-localRankB D W)+
    (Module.finrank ℂ (gramSpan F W ⊤)-localRankB F W)
  change _=Module.finrank ℂ (gramSpan D W ⊤)+Module.finrank ℂ (gramSpan F W ⊤) at H₁
  change _=localRankB D W+localRankB F W at H₂
  rw [H₁,H₂]
  omega

#print axioms actual_surplus_adds_in_disjoint_second_split

/-- At an actual saturated old surplus-one compression (dimension at
least d+2), every positively-surplus second core split off from the
rest is product-free provided it has no rank-one second slice.
Otherwise one first coordinate removes its product and all surplus.
This implements the first key implication in the edge equality proof;
it does not use a low-rank core classification. -/
theorem saturated_old_surplus_one_core_has_product_free_range
    {A B E E' I J : Type} [Fintype I] [Fintype J]
    [AddCommGroup A] [Module ℂ A] [FiniteDimensional ℂ A]
    [AddCommGroup B] [Module ℂ B] [FiniteDimensional ℂ B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup E'] [InnerProductSpace ℂ E'] [FiniteDimensional ℂ E']
    (C : A →ₗ[ℂ] B →ₗ[ℂ] E) (Cp : A → B →ₗ[ℂ] E')
    (g : CrossGram (fun a b => C a b) (fun a b => Cp a b))
    (fullA : ∀ a, (∀ b, C a b=0) → a=0)
    (fullB : ∀ b, (∀ a, C a b=0) → b=0)
    (noRows : NoMatchedProductRow (fun a b => C a b) (fun a b => Cp a b))
    (d : ℕ) (dimE : Module.finrank ℂ E=Module.finrank ℂ B+d)
    (U : Submodule ℂ A) (hU : d+2≤Module.finrank ℂ U) (hs : surplus C U=1)
    (Q R : Submodule ℂ B) (hQR : IsCompl Q R)
    (D : U →ₗ[ℂ] B →ₗ[ℂ] E) (hD : D=C.comp U.subtype)
    (hd : Disjoint (gramSpan D ⊤ Q) (gramSpan D ⊤ R))
    (F : U →ₗ[ℂ] Q →ₗ[ℂ] E) (hF : F=(LinearMap.domRestrict' Q).comp D)
    (corePos : 0<surplus F ⊤)
    (htwo : ∀ b : Q, b≠0 → 2≤Module.finrank ℂ (LinearMap.range (F.flip b)))
    (e : Basis I ℂ U) (f : Basis J ℂ Q) (x : I → ℂ) (y : J → ℂ)
    (hx : (fun p : I×J => x p.1*y p.2)≠0) :
    (fun p : I×J => x p.1*y p.2) ∉
      LinearMap.range (actualGramMatrix (fun p : I×J => F (e p.1) (f p.2))).mulVecLin := by
  classical
  intro hprod
  let Fr := (LinearMap.domRestrict' R).comp D
  have gD : CrossGram (fun a b => D a b) (fun a b => Cp a b) := by
    subst D
    exact fun a x b y => g a x b y
  have gF : CrossGram (fun a b => F a b) (fun a b => Cp a b) := by
    subst F
    exact fun a x b y => gD a x b y
  have gR : CrossGram (fun a b => Fr a b) (fun a b => Cp a b) :=
    fun a x b y => gD a x b y
  have htop : surplus D ⊤=1 := by
    rw [hD,surplus_first_restriction_eq_of_map]
    simpa using hs
  have add (W : Submodule ℂ U) : surplus D W=surplus F W+surplus Fr W := by
    rw [hF]
    exact actual_surplus_adds_in_disjoint_second_split D (fun a b => Cp a b) gD Q R hQR hd W
  have hsum := add ⊤
  have hcoreOne : surplus F ⊤=1 := by omega
  have hRzero : surplus Fr ⊤=0 := by omega
  let U₁ : Submodule ℂ U := ⊤
  let e₁ := e.map Submodule.topEquiv.symm
  have he (i : I) : (e₁ i:U)=e i := rfl
  have hProd' : (fun p : I×J => x p.1*y p.2) ∈
      LinearMap.range (actualGramMatrix (fun p : I×J => F (e₁ p.1) (f p.2))).mulVecLin := by
    simpa only [he] using hprod
  have ht (b : Q) (hb : b≠0) :
      2≤Module.finrank ℂ (LinearMap.range ((F.comp U₁.subtype).flip b)) := by
    have hrange : LinearMap.range ((F.comp U₁.subtype).flip b)=LinearMap.range (F.flip b) := by
      ext v
      constructor
      · rintro ⟨u,rfl⟩
        exact ⟨(u:U),rfl⟩
      · rintro ⟨u,rfl⟩
        exact ⟨⟨u,Submodule.mem_top⟩,rfl⟩
    rw [hrange]
    exact htwo b hb
  obtain ⟨W,_,hW,_,_,hSW⟩ := product_in_compression_range_exact_dimension_surplus_step
    F (fun a b => Cp a b) gF U₁ e₁ f x y hx hProd' ht
  change surplus F W+1≤surplus F ⊤ at hSW
  have hFW : surplus F W=0 := by omega
  have hRW : surplus Fr W=0 := by
    have H := surplus_mono gR (compressed_local_rank_bound_from_crossgram Fr _ gR) (le_top : W≤⊤)
    omega
  have hW0 : surplus C (W.map U.subtype)=0 := by
    rw [←surplus_first_restriction_eq_of_map,←hD,add,hFW,hRW]
  have hn := (Submodule.equivMapOfInjective U.subtype Subtype.val_injective W).finrank_eq
  have hwStop := row_exclusion_zero_surplus_old_first_dimension_le_surplus C Cp g fullA fullB
    (W.map U.subtype) hW0 noRows d dimE
  change Module.finrank ℂ W+1=Module.finrank ℂ (⊤ : Submodule ℂ U) at hW
  rw [finrank_top] at hW
  omega

#print axioms saturated_old_surplus_one_core_has_product_free_range

end PPTRank
