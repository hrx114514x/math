import Suite.RankV10ActualProductSurplusOnePurePacketSharpStop
import Suite.RankV10LiteralExtremeSurplusOneNoSaturation
namespace PPTRank
open scoped InnerProductSpace Matrix ComplexOrder
set_option maxHeartbeats 4400000

/-- The literal surplus-one stopping theorem, reducing only to the
genuine retained first-rank-two branch. The supplied branch is
on the exact effective compression constructed inside this proof,
not on an unproved rank, grouping, or geometry certificate. -/
theorem literal_sharp_surplus_one_stop_from_actual_two_core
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
    (top : surplus C ⊤=d)
    (a : Basis I₀ ℂ A) (b : Basis J₀ ℂ B) (X : Matrix (I₀×J₀) (I₀×J₀) ℂ)
    (hX : X=actualGramMatrix (fun p : I₀×J₀=>C (a p.1) (b p.2)))
    (extreme : ∀ Y Z,Y+Z=X → Y.PosSemidef → (partialFirst Y).PosSemidef →
      Z.PosSemidef → (partialFirst Z).PosSemidef → ∃ r : ℝ,0≤r ∧ Y=(r:ℂ) • X)
    (stopTwo : ∀ (U : Submodule ℂ A),surplus C U=1→Module.finrank ℂ U=d+1→
      ∀ (P : ActualPureSecondPeeling (C.comp U.subtype))
        (T : Submodule ℂ U) (S : Submodule ℂ E)
        (f : U→ₗ[ℂ] T) (D : T→ₗ[ℂ] P.retained→ₗ[ℂ] S) (Dp : T→ₛₗ[starRingEnd ℂ] P.retained→ₗ[ℂ] E'),
        Function.Surjective f→
        (∀ u : U,∀ z : P.retained,(D (f u) z:E)=C u z)→
        CrossGram (fun a b=>D a b) (fun a b=>Dp a b)→
        (∀ a,(∀ b,D a b=0)→a=0)→ (∀ b,(∀ a,D a b=0)→b=0)→
        (∀ b : P.retained,b≠0→2≤Module.finrank ℂ (LinearMap.range (D.flip b)))→
        gramSpan D ⊤ ⊤=⊤→Module.finrank ℂ S=Module.finrank ℂ P.retained+1→
        Module.finrank ℂ T=2→Module.finrank ℂ U≤d) :
    ∀ U : Submodule ℂ A,surplus C U≤1→Module.finrank ℂ U≤d := by
  classical
  intro U hOld
  by_cases h0 : surplus C U=0
  · exact row_exclusion_zero_surplus_old_first_dimension_le_surplus C (fun a=>Cp a)
      g fullA fullB U h0 noRows d dimE
  have hU : surplus C U=1 := by omega
  by_contra! big
  have upper := literal_extreme_surplus_one_first_dimension_le_d_succ
    C Cp g fullA fullB noRows d hd dimE U hU a b X hX extreme
  have tight : Module.finrank ℂ U=d+1 := by omega
  let C₀ := C.comp U.subtype
  let Cp₀ := Cp.comp U.subtype
  have g₀ : CrossGram (fun a b=>C₀ a b) (fun a b=>Cp₀ a b) := fun a v b y=>g a v b y
  obtain ⟨P⟩ := actual_pure_second_peeling_packet_exists C₀ (fun a b=>Cp₀ a b) g₀
  obtain ⟨T,S,f,D,Dp,hf,hD,gD,hT,hB,hSecond,hSpan,hPres,hdS⟩ :=
    actual_effective_retained_core_of_pure_packet C₀ Cp₀ g₀ P
  have hEq : surplus C₀ ⊤=surplus C U := by
    have H := surplus_first_restriction_eq_of_map C U ⊤
    rw [Submodule.map_top,Submodule.range_subtype] at H
    exact H
  have dimS : Module.finrank ℂ S=Module.finrank ℂ P.retained+1 := by rw [hdS,hEq,hU]
  let tB := Module.finBasis ℂ T
  let qB := Module.finBasis ℂ P.retained
  have rankCore {K : Type} [Fintype K] (t : Basis K ℂ T) :
      Module.finrank ℂ (LinearMap.range (actualGramMatrix
        (fun p : K×Fin (Module.finrank ℂ P.retained) => D (t p.1) (qB p.2))).mulVecLin)=
        Module.finrank ℂ P.retained+1 := by
    have hbasis : Submodule.span ℂ (Set.range (fun p : K×Fin (Module.finrank ℂ P.retained) =>
        D (t p.1) (qB p.2)))=gramSpan D ⊤ ⊤ := by
      apply le_antisymm
      · apply Submodule.span_le.mpr
        rintro _ ⟨⟨i,j⟩,rfl⟩
        exact Submodule.subset_span ⟨t i,Submodule.mem_top,qB j,Submodule.mem_top,rfl⟩
      · apply Submodule.span_le.mpr
        rintro _ ⟨x,_,y,_,rfl⟩
        rw [←t.sum_repr x,←qB.sum_repr y]
        simp only [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply]
        exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _
          (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨(i,j),rfl⟩))
    rw [matrix_gram_range_finrank_eq_column_span,hbasis,hSpan,finrank_top,dimS]
  let M := actualGramMatrix (fun p : Fin (Module.finrank ℂ T)×Fin (Module.finrank ℂ P.retained) =>
    D (tB p.1) (qB p.2))
  have hM : Module.finrank ℂ (LinearMap.range M.mulVecLin)=Module.finrank ℂ P.retained+1 :=
    rankCore tB
  have qPos : 0<Module.finrank ℂ P.retained := by
    have r := Submodule.finrank_le (LinearMap.range M.mulVecLin)
    rw [hM,Module.finrank_fintype_fun_eq_card,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin] at r
    by_contra! neq
    have Z : Module.finrank ℂ P.retained=0 := by omega
    simp [Z] at r
  obtain ⟨z,hz⟩ := Module.finrank_pos_iff_exists_ne_zero.mp qPos
  have lower := hSecond z hz
  have rr := (D.flip z).finrank_range_add_finrank_ker
  by_cases h3 : 3≤Module.finrank ℂ T
  · by_cases hasProd : ∃ x : Fin (Module.finrank ℂ T)→ℂ,∃ y : Fin (Module.finrank ℂ P.retained)→ℂ,
        (fun p : Fin (Module.finrank ℂ T)×Fin (Module.finrank ℂ P.retained)=>x p.1*y p.2)≠0 ∧
        (fun p : Fin (Module.finrank ℂ T)×Fin (Module.finrank ℂ P.retained)=>x p.1*y p.2)∈
          LinearMap.range M.mulVecLin
    · obtain ⟨x,y,hn,hr⟩ := hasProd
      have H := actual_product_containing_surplus_one_retained_core_sharp_stop C (fun a=>Cp a) g
        noRows fullA fullB U P d dimE hU f hf D (fun a=>Dp a) S.subtypeₗᵢ hD gD hT hB
        h3 hSpan dimS hSecond (tB.map Submodule.topEquiv.symm) qB x y hn (by exact hr)
      omega
    · have free : ∀ (x : Fin (Module.finrank ℂ T)→ℂ) (y : Fin (Module.finrank ℂ P.retained)→ℂ),
          (fun p : Fin (Module.finrank ℂ T)×Fin (Module.finrank ℂ P.retained)=>x p.1*y p.2)≠0 →
          (fun p : Fin (Module.finrank ℂ T)×Fin (Module.finrank ℂ P.retained)=>x p.1*y p.2)∉
            LinearMap.range M.mulVecLin := fun x y hn hr=>hasProd ⟨x,y,hn,hr⟩
      have hMr : Module.finrank ℂ (LinearMap.range M.mulVecLin)=Fintype.card (Fin (Module.finrank ℂ P.retained))+1 := by
        simpa only [Fintype.card_fin] using hM
      have eqThree := actual_product_free_surplus_one_core_first_rank_three (A:=T) (B:=P.retained) (E:=S) (E':=E') D (fun a=>Dp a)
        gD hT hB tB qB M rfl hMr dimS free
      let ec := finCongr eqThree
      let t := tB.reindex ec
      let K := actualGramMatrix (fun p : Fin 3×Fin (Module.finrank ℂ P.retained) => D (t p.1) (qB p.2))
      have Kfree : ∀ (x : Fin 3→ℂ) (y : Fin (Module.finrank ℂ P.retained)→ℂ),
          (fun p : Fin 3×Fin (Module.finrank ℂ P.retained)=>x p.1*y p.2)≠0 →
          (fun p : Fin 3×Fin (Module.finrank ℂ P.retained)=>x p.1*y p.2)∉LinearMap.range K.mulVecLin := by
        intro x y hn hr
        let em := Equiv.prodCongr ec (Equiv.refl (Fin (Module.finrank ℂ P.retained)))
        have nz : (fun p : Fin (Module.finrank ℂ T)×Fin (Module.finrank ℂ P.retained)=>
            x (ec p.1)*y p.2)≠0 := by
          intro zz
          apply hn
          funext p
          obtain ⟨q,rfl⟩ := em.surjective p
          exact congrFun zz q
        apply free (fun i=>x (ec i)) y nz
        obtain ⟨w,hw⟩ := hr
        refine ⟨w ∘ em,?_⟩
        have eq (p q) : M p q=K (em p) (em q) := by
          change ⟪D (tB p.1) (qB p.2),D (tB q.1) (qB q.2)⟫_ℂ=
            ⟪D (t (ec p.1)) (qB p.2),D (t (ec q.1)) (qB q.2)⟫_ℂ
          simp [t,Basis.reindex_apply]
        funext p
        have hh := congrFun hw (em p)
        change (K.mulVec w) (em p)=x (ec p.1)*y p.2 at hh
        rw [←hh]
        change ∑ q,M p q*w (em q)=∑ q,K (em p) q*w q
        simpa only [eq] using (Equiv.sum_comp em (fun q=>K (em p) q*w q))
      have large : 3<Module.finrank ℂ A := by
        have uA := Submodule.finrank_le U
        by_cases sm : 3<Module.finrank ℂ A
        · exact sm
        have sm' : Module.finrank ℂ A≤3 := Nat.le_of_not_gt sm
        have E : Module.finrank ℂ U=Module.finrank ℂ A := by omega
        have TU := Submodule.eq_top_of_finrank_eq E
        rw [TU,top] at hU
        omega
      exact actual_product_free_three_core_with_pure_packet_excludes_extreme C Cp g fullA U P f hf
        D S.subtypeₗᵢ hD hT hB t large a b X hX extreme K rfl (rankCore t) Kfree
  · have H := stopTwo U hU tight P T S f D Dp hf hD gD hT hB hSecond hSpan dimS (by omega)
    omega

#print axioms literal_sharp_surplus_one_stop_from_actual_two_core
end PPTRank
