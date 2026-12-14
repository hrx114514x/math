import Suite.RankV10ActualPurePacketExternalGeometry
import Suite.RankV10ActualPurePacketInnerSecondSection
import Suite.RankV10ActualPurePacketInnerGramRank
import Suite.RankV10ActualRankTwoPacketExternalSaturation
import Suite.RankV10ActualExternalGeometryPrimedCompletion
import Suite.RankV10ActualNormalizedTwoCoreFixedShift
import Suite.RankV10ActualInnerEffectiveRankWitnesses
import Suite.RankV10LiteralSharpThreeDSubTwoFromTwoCore
import Mathlib.LinearAlgebra.Dual.Lemmas

namespace PPTRank
open scoped BigOperators InnerProductSpace Matrix ComplexOrder
set_option maxHeartbeats 6500000

/-- The actual first-rank-two packet from the literal surplus-one
compression cannot attain the oversize old first dimension. The
grouping, rank, orthogonality, normalized negative directions, fixed
section, and both cone summands are constructed from the same packet. -/
theorem actual_tight_two_core_packet_not_extreme
    {A B E E' I₀ J₀ : Type} [Fintype I₀] [Fintype J₀]
    [NormedAddCommGroup A] [NormedSpace ℂ A] [FiniteDimensional ℂ A]
    [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup E'] [InnerProductSpace ℂ E'] [FiniteDimensional ℂ E']
    (C : A→ₗ[ℂ] B→ₗ[ℂ] E) (Cp : A→B→ₗ[ℂ] E')
    (g : CrossGram (fun a b=>C a b) (fun a b=>Cp a b))
    (fullA : ∀ a,(∀ b,C a b=0)→a=0) (fullB : ∀ b,(∀ a,C a b=0)→b=0)
    (noRows : NoMatchedProductRow (fun a b=>C a b) (fun a b=>Cp a b))
    (d : ℕ) (hd : 2≤d) (dimE : Module.finrank ℂ E=Module.finrank ℂ B+d)
    (a : Basis I₀ ℂ A) (b : Basis J₀ ℂ B) (X : Matrix (I₀×J₀) (I₀×J₀) ℂ)
    (hX : X=actualGramMatrix (fun p : I₀×J₀=>C (a p.1) (b p.2)))
    (extreme : ∀ Y Z,Y+Z=X → Y.PosSemidef → (partialFirst Y).PosSemidef →
      Z.PosSemidef → (partialFirst Z).PosSemidef → ∃ r : ℝ,0≤r ∧ Y=(r:ℂ)•X)
    (U : Submodule ℂ A) (sU : surplus C U=1) (bigU : Module.finrank ℂ U=d+1)
    (D : ActualPureSecondPeeling (C.comp U.subtype))
    (T : Submodule ℂ U) (S : Submodule ℂ E)
    (f : U→ₗ[ℂ] T) (F : T→ₗ[ℂ] D.retained→ₗ[ℂ] S)
    (hf : Function.Surjective f)
    (hF : ∀ u : U,∀ z : D.retained,(F (f u) z:E)=C u z)
    (fullT : ∀ t,(∀ z,F t z=0)→t=0)
    (fullR : ∀ z,(∀ t,F t z=0)→z=0)
    (hSpan : gramSpan F ⊤ ⊤=⊤)
    (hRank : Module.finrank ℂ S=Module.finrank ℂ D.retained+1)
    (rankT : Module.finrank ℂ T=2) : False := by
  classical
  have core (u : U) (hu : f u=0) (z : D.retained) : C u z=0 := by
    calc
      C u z=(F (f u) z:E) := (hF u z).symm
      _=0 := by simp [hu]
  obtain ⟨Γ,hΓ,l,n,hn,heq,hN,emb,P,J,R,ext,distinct,hP,crossP,old,split,inner,extSum,ret,inn⟩ :=
    actual_pure_packet_exports_external_geometry C U D f hf core
  letI : Fintype Γ := hΓ
  letI (i : Γ) : Fintype (n i) := hn i
  letI (i : Γ) : DecidableEq (n i) := heq i
  letI (i : Γ) : Nonempty (n i) := hN i
  let W := (LinearMap.ker f).dualAnnihilator
  have inner' (u : U) (hu : ∀ w : W,w.1 u=0) (y : B) : C u (R y)=0 := by
    have m : u∈LinearMap.ker f :=
      (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff (LinearMap.ker f) u).mp
        (fun w hw=>hu ⟨w,hw⟩)
    exact inner u (LinearMap.mem_ker.mp m) y
  obtain ⟨Jp,u₀,K,gen,oldp,hu₀,cover,sep⟩ :=
    actual_old_external_geometry_supplies_primed_embeddings_and_generators
      C Cp g U W l ext distinct n emb P hP J old R split inner'
  let Q := LinearMap.range (actualPureInnerSecondEmbedding C U D f)
  obtain ⟨π,_,tQ,sRem⟩ :=
    actual_pure_packet_inner_chart_reads_old_external_remainder
      C U D f n P emb R split (by
        first
        | exact extSum
        | intro x
          rw [extSum]
          congr 1 <;> apply actual_finite_sum_is_independent_of_index_instance) ret inn
  obtain ⟨e,he,hfac,hFirst,hSecond⟩ :=
    actual_pure_inner_second_has_exact_first_and_full_second C U D f hf F S.subtypeₗᵢ
      hF fullT fullR
  have rankIn : Module.finrank ℂ (gramSpan C U Q)=Module.finrank ℂ Q+1 :=
    actual_pure_inner_second_preserves_true_old_gram_surplus_one C U D f hf S F hF hSpan hRank
  have hh : 2<Module.finrank ℂ U := by omega
  obtain ⟨dimIn,nt,k⟩ := actual_inner_effective_first_range_and_block_witnesses
    C U Q f e he hfac hFirst rankT hh
  have htwo (z : B) (hz : z≠0) : 2≤Module.finrank ℂ (LinearMap.range (C.flip z)) := by
    apply Classical.byContradiction
    intro h
    have nz : Module.finrank ℂ (LinearMap.range (C.flip z))≠0 := by
      intro hzrank
      have H := LinearMap.range_eq_bot.mp (Submodule.finrank_eq_zero.mp hzrank)
      exact hz (fullB z fun a=>DFunLike.congr_fun H a)
    exact row_exclusion_has_no_rank_one_second_slice C (fun a b=>Cp a b) g fullB
        z hz (by omega) noRows
  have sat : Fintype.card Γ+surplus C U=d :=
    actual_tight_two_core_external_geometry_saturates C Cp g fullA fullB noRows
      U f hf l ext distinct n emb P hP crossP J old R split inner d dimE bigU sU rankT
  have qle : Q≤⨅ i,LinearMap.ker (P i) := by
    intro x hx
    exact (Submodule.mem_iInf _).mpr (fun i=>LinearMap.mem_ker.mpr (tQ ⟨x,hx⟩ i))
  have qCover : (⨅ i,LinearMap.ker (P i))≤Q⊔zeroFiber C U := by
    intro x hx
    have Z := sRem x (fun i=>LinearMap.mem_ker.mp ((Submodule.mem_iInf _).mp hx i))
    exact Submodule.mem_sup.mpr ⟨(π x:B),(π x).property,x-(π x:B),Z,by abel⟩
  obtain ⟨H,hH⟩ := Submodule.exists_isCompl U
  obtain ⟨shift,_,hs⟩ := actual_normalized_two_core_has_fixed_shift C Cp g U H hH htwo
    (Module.finBasis ℂ H) (Module.finBasis ℂ (zeroFiber C U)) (Module.finBasis ℂ E)
    Q dimIn rankIn hSecond d dimE sat noRows l n K emb P hP crossP J Jp old oldp u₀ hu₀
    gen cover sep qle qCover
  refine actual_grouped_two_core_fixed_section_excludes_extreme C Cp g fullA fullB U l n K
    emb P hP crossP J Jp old oldp u₀ hu₀ gen cover sep Q π tQ sRem hSecond nt k shift ?_ a b X hX extreme
  intro x q
  obtain ⟨hl,hr⟩ := hs x q
  exact ⟨hl,by rwa [←actualOldInnerPrimedSpan_eq_groupSpan]⟩

/-- Literal extreme full-support Gram matrices satisfy the original
sharp 3d−2 bound, with the formerly missing two-first branch now
discharged from the actual packet rather than an input hypothesis. -/
theorem literal_extreme_ppt_first_dimension_le_three_surplus_sub_two_complete
    {A B E E' I₀ J₀ : Type} [Fintype I₀] [Fintype J₀]
    [NormedAddCommGroup A] [NormedSpace ℂ A] [FiniteDimensional ℂ A]
    [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup E'] [InnerProductSpace ℂ E'] [FiniteDimensional ℂ E']
    (C : A→ₗ[ℂ] B→ₗ[ℂ] E) (Cp : A→ₛₗ[starRingEnd ℂ] B→ₗ[ℂ] E')
    (g : CrossGram (fun a b=>C a b) (fun a b=>Cp a b))
    (fullA : ∀ a,(∀ b,C a b=0)→a=0) (fullB : ∀ b,(∀ a,C a b=0)→b=0)
    (noRows : NoMatchedProductRow (fun a b=>C a b) (fun a b=>Cp a b))
    (d : ℕ) (hd : 2≤d) (dimE : Module.finrank ℂ E=Module.finrank ℂ B+d)
    (hspan : gramSpan C ⊤ ⊤=⊤)
    (a : Basis I₀ ℂ A) (b : Basis J₀ ℂ B) (X : Matrix (I₀×J₀) (I₀×J₀) ℂ)
    (hX : X=actualGramMatrix (fun p : I₀×J₀=>C (a p.1) (b p.2)))
    (extreme : ∀ Y Z,Y+Z=X → Y.PosSemidef → (partialFirst Y).PosSemidef →
      Z.PosSemidef → (partialFirst Z).PosSemidef → ∃ r : ℝ,0≤r ∧ Y=(r:ℂ)•X) :
    Module.finrank ℂ A≤3*d-2 := by
  have zv : zeroFiber C ⊤=⊥ := by
    refine le_antisymm ?_ bot_le
    intro x hx
    rw [Submodule.mem_bot]
    exact fullB x (fun a=>mem_zeroFiber.mp hx a Submodule.mem_top)
  have top : surplus C ⊤=d := by
    unfold surplus localRankB
    rw [zv,finrank_bot,Nat.sub_zero,hspan,finrank_top,dimE]
    omega
  apply literal_sharp_three_d_sub_two_from_actual_two_core C Cp g fullA fullB noRows d hd dimE
     top a b X hX extreme
  intro U sU bigU P T S f F _ hf hF _ fullT fullR _ hSpan hRank rankT
  exact (actual_tight_two_core_packet_not_extreme C (fun a=>Cp a) g fullA fullB noRows
    d hd dimE a b X hX extreme U sU bigU P T S f F hf hF fullT fullR hSpan hRank rankT).elim

end PPTRank

#print axioms PPTRank.actual_tight_two_core_packet_not_extreme
#print axioms PPTRank.literal_extreme_ppt_first_dimension_le_three_surplus_sub_two_complete

