import Suite.RankV10RankOneSecondSplitBudget
import Suite.RankMaximalSlice
import Suite.RankV10ActualSingleCoreDescent
open scoped InnerProductSpace
namespace PPTRank
set_option maxHeartbeats 3500000

/-- Both actual ranks add on a complemented split whose old Gram
spans are disjoint. The addition remains exact after restricting
to any first subspace, so removed pure second lines cost no surplus
on any later compression, not just at the original first support. -/
theorem disjoint_second_split_actual_compressed_ranks_add
    {A B E : Type} [AddCommGroup A] [Module ℂ A]
    [AddCommGroup B] [Module ℂ B] [FiniteDimensional ℂ B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    (C : A →ₗ[ℂ] B →ₗ[ℂ] E) (R L : Submodule ℂ B)
    (hComp : IsCompl R L)
    (hdisj : Disjoint (gramSpan C ⊤ R) (gramSpan C ⊤ L)) (U : Submodule ℂ A) :
    let D := (LinearMap.domRestrict' R).comp C
    let F := (LinearMap.domRestrict' L).comp C
    Module.finrank ℂ (gramSpan C U ⊤) = Module.finrank ℂ (gramSpan D U ⊤) +
      Module.finrank ℂ (gramSpan F U ⊤) ∧
    localRankB C U=localRankB D U+localRankB F U := by
  let D := (LinearMap.domRestrict' R).comp C
  let F := (LinearMap.domRestrict' L).comp C
  let V := zeroFiber C U
  let VR := (zeroFiber D U).map R.subtype
  let VL := (zeroFiber F U).map L.subtype
  let p := R.linearProjOfIsCompl L hComp
  let q := L.linearProjOfIsCompl R hComp.symm
  have split (b : B) : (p b:B)+(q b:B)=b :=
    Submodule.linear_proj_add_linearProjOfIsCompl_eq_self hComp b
  have hDR : gramSpan D U ⊤=gramSpan C U R := by
    refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
    · rintro z ⟨a,ha,b,_,rfl⟩
      exact Submodule.subset_span ⟨a,ha,b,b.2,rfl⟩
    · rintro z ⟨a,ha,b,hb,rfl⟩
      exact Submodule.subset_span ⟨a,ha,⟨b,hb⟩,Submodule.mem_top,rfl⟩
  have hFL : gramSpan F U ⊤=gramSpan C U L := by
    refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
    · rintro z ⟨a,ha,b,_,rfl⟩
      exact Submodule.subset_span ⟨a,ha,b,b.2,rfl⟩
    · rintro z ⟨a,ha,b,hb,rfl⟩
      exact Submodule.subset_span ⟨a,ha,⟨b,hb⟩,Submodule.mem_top,rfl⟩
  have hG : gramSpan C U R ⊔ gramSpan C U L = gramSpan C U ⊤ := by
    apply le_antisymm (sup_le (gramSpan_mono C le_rfl le_top) (gramSpan_mono C le_rfl le_top))
    apply Submodule.span_le.mpr
    rintro z ⟨a,ha,b,_,rfl⟩
    refine Submodule.mem_sup.mpr ⟨C a (p b),Submodule.subset_span ⟨a,ha,_,(p b).2,rfl⟩,
      C a (q b),Submodule.subset_span ⟨a,ha,_,(q b).2,rfl⟩,?_⟩
    rw [←map_add,split]
  have hGD : Disjoint (gramSpan C U R) (gramSpan C U L) :=
    hdisj.mono (gramSpan_mono C le_top le_rfl) (gramSpan_mono C le_top le_rfl)
  have hVR : VR≤R := by rintro b ⟨x,_,rfl⟩; exact x.2
  have hVL : VL≤L := by rintro b ⟨x,_,rfl⟩; exact x.2
  have hV : VR ⊔ VL=V := by
    apply le_antisymm
    · apply sup_le <;> rintro b ⟨x,hx,rfl⟩ <;>
        exact mem_zeroFiber.mpr (fun a ha => mem_zeroFiber.mp hx a ha)
    · intro b hb
      apply Submodule.mem_sup.mpr
      have h0 (a : A) (ha : a ∈ U) : C a (p b)+C a (q b)=0 := by
        rw [←map_add,split,mem_zeroFiber.mp hb a ha]
      have hzero (a : A) (ha : a ∈ U) : C a (p b)=0 ∧ C a (q b)=0 := by
        have h1 : C a (p b) ∈ gramSpan C U R :=
          Submodule.subset_span ⟨a,ha,_,(p b).2,rfl⟩
        have h2 : C a (q b) ∈ gramSpan C U L :=
          Submodule.subset_span ⟨a,ha,_,(q b).2,rfl⟩
        have he := eq_neg_of_add_eq_zero_left (h0 a ha)
        have h10 := Submodule.disjoint_def.mp hGD _ h1
          (he ▸ (gramSpan C U L).neg_mem h2)
        exact ⟨h10,by simpa only [h10,zero_add] using h0 a ha⟩
      exact ⟨p b,⟨p b,mem_zeroFiber.mpr fun a ha => (hzero a ha).1,rfl⟩,
        q b,⟨q b,mem_zeroFiber.mpr fun a ha => (hzero a ha).2,rfl⟩,split b⟩
  have hVdim := Submodule.finrank_sup_add_finrank_inf_eq VR VL
  rw [hV,(hComp.disjoint.mono hVR hVL).eq_bot,finrank_bot,add_zero] at hVdim
  have hVRdim : Module.finrank ℂ VR=Module.finrank ℂ (zeroFiber D U) :=
    (Submodule.equivMapOfInjective R.subtype Subtype.val_injective (zeroFiber D U)).finrank_eq.symm
  have hVLdim : Module.finrank ℂ VL=Module.finrank ℂ (zeroFiber F U) :=
    (Submodule.equivMapOfInjective L.subtype Subtype.val_injective (zeroFiber F U)).finrank_eq.symm
  have hbDim := Submodule.finrank_add_eq_of_isCompl hComp
  have hD := Submodule.finrank_le (zeroFiber D U)
  have hF := Submodule.finrank_le (zeroFiber F U)
  have hGdim := Submodule.finrank_sup_add_finrank_inf_eq (gramSpan C U R) (gramSpan C U L)
  rw [hG,hGD.eq_bot,finrank_bot,add_zero,←hDR,←hFL] at hGdim
  refine ⟨hGdim,?_⟩
  change Module.finrank ℂ B - Module.finrank ℂ V =
    (Module.finrank ℂ R - Module.finrank ℂ (zeroFiber D U)) +
    (Module.finrank ℂ L - Module.finrank ℂ (zeroFiber F U))
  omega

#print axioms disjoint_second_split_actual_compressed_ranks_add

/-- The same rank-one split preserves surplus after every subsequent
first restriction. This permits recursive deletion before selecting an
actual maximal fiber, without changing any later descent budget. -/
theorem rank_one_second_split_preserves_surplus_on_all_first_restrictions
    {A B E E' : Type}
    [AddCommGroup A] [Module ℂ A] [FiniteDimensional ℂ A]
    [AddCommGroup B] [Module ℂ B] [FiniteDimensional ℂ B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup E'] [InnerProductSpace ℂ E']
    (C : A →ₗ[ℂ] B →ₗ[ℂ] E) (Cp : A → B → E')
    (g : CrossGram (fun a b => C a b) Cp)
    (b₀ : B) (hrank : Module.finrank ℂ (LinearMap.range (C.flip b₀)) = 1) :
    ∃ R : Submodule ℂ B, Module.finrank ℂ R+1=Module.finrank ℂ B ∧
      ∀ U : Submodule ℂ A, surplus ((LinearMap.domRestrict' R).comp C) U=surplus C U := by
  obtain ⟨R,hb,hR,hd,hSup,hRank⟩ := rank_one_second_slice_exact_gram_and_second_dimension_drop C Cp g b₀ hrank
  let L := Submodule.span ℂ ({b₀} : Set B)
  have hb0 : b₀ ≠ 0 := fun h => hb (h.symm ▸ R.zero_mem)
  have hL : Module.finrank ℂ L=1 := finrank_span_singleton hb0
  have hComp : IsCompl R L := by
    apply (Submodule.isCompl_iff_disjoint R L (by omega)).2
    rw [Submodule.disjoint_def]
    rintro x hx hs
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hs
    by_cases hc : c=0
    · simp [hc]
    · exact (hb ((R.smul_mem_iff hc).mp hx)).elim
  let F := (LinearMap.domRestrict' L).comp C
  have hFT : gramSpan F ⊤ ⊤ = gramSpan C ⊤ L := by
    refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
    · rintro _ ⟨a,ha,b,_,rfl⟩
      exact Submodule.subset_span ⟨a,ha,b,b.2,rfl⟩
    · rintro _ ⟨a,ha,b,hb,rfl⟩
      exact Submodule.subset_span ⟨a,ha,⟨b,hb⟩,Submodule.mem_top,rfl⟩
  have hFL : Module.finrank ℂ (gramSpan F ⊤ ⊤)=1 := by
    have H := Submodule.finrank_sup_add_finrank_inf_eq (gramSpan C ⊤ R) (gramSpan C ⊤ L)
    rw [hSup,hd.eq_bot,finrank_bot,add_zero,←hFT] at H
    omega
  refine ⟨R,hR,?_⟩
  intro U
  have hF (U : Submodule ℂ A) : Module.finrank ℂ (gramSpan F U ⊤) ≤ 1 :=
    (Submodule.finrank_mono (gramSpan_mono F le_top le_rfl)).trans_eq hFL
  have gF : CrossGram (fun a b => F a b) (fun a b => Cp a b) := fun a x b y => g a x b y
  have hFge := local_rank_le_gram_rank (compressed_local_rank_bound_from_crossgram F _ gF) U
  have hFeq : Module.finrank ℂ (gramSpan F U ⊤)=localRankB F U := by
    by_cases h0 : localRankB F U=0
    · have hZ : zeroFiber F U=⊤ := by
        apply Submodule.eq_top_of_finrank_eq
        have hle := Submodule.finrank_le (zeroFiber F U)
        unfold localRankB at h0
        omega
      have hG : gramSpan F U ⊤=⊥ := by
        apply le_antisymm (Submodule.span_le.mpr ?_) bot_le
        rintro _ ⟨a,ha,b,_,rfl⟩
        have hb : b ∈ zeroFiber F U := hZ.symm ▸ Submodule.mem_top
        rw [mem_zeroFiber.mp hb a ha]; exact Submodule.zero_mem _
      rw [hG,finrank_bot,h0]
    · have hh := hF U
      omega
  have H := disjoint_second_split_actual_compressed_ranks_add C R L hComp hd U
  obtain ⟨H₁,H₂⟩ := H
  unfold surplus
  change _=Module.finrank ℂ (gramSpan C U ⊤)-localRankB C U
  rw [H₁,H₂,show Module.finrank ℂ (gramSpan ((LinearMap.domRestrict' L).comp C) U ⊤)=
      localRankB ((LinearMap.domRestrict' L).comp C) U from hFeq]
  omega

#print axioms rank_one_second_split_preserves_surplus_on_all_first_restrictions

/-- Actual surplus is unchanged under any injective realization of its
target Gram space. In particular the target can be trimmed to its true
linearized Gram span without changing any compression. -/
theorem surplus_eq_of_injective_target_realization
    {A B E F : Type} [AddCommGroup A] [Module ℂ A]
    [AddCommGroup B] [Module ℂ B] [FiniteDimensional ℂ B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
    (C : A →ₗ[ℂ] B →ₗ[ℂ] E) (D : A →ₗ[ℂ] B →ₗ[ℂ] F)
    (J : F →ₗ[ℂ] E) (hJ : Function.Injective J)
    (h : ∀ a b, J (D a b)=C a b) (U : Submodule ℂ A) :
    surplus D U=surplus C U := by
  have hV : zeroFiber D U=zeroFiber C U := by
    ext b
    constructor
    · intro hb
      apply mem_zeroFiber.mpr
      intro a ha
      rw [←h,mem_zeroFiber.mp hb a ha,map_zero]
    · intro hb
      apply mem_zeroFiber.mpr
      intro a ha
      apply hJ
      rw [h,mem_zeroFiber.mp hb a ha,map_zero]
  have hG : (gramSpan D U ⊤).map J=gramSpan C U ⊤ := by
    unfold gramSpan
    rw [Submodule.map_span]
    congr 1
    ext y
    constructor
    · rintro ⟨x,⟨a,ha,b,_,rfl⟩,rfl⟩
      exact ⟨a,ha,b,Submodule.mem_top,(h a b).symm⟩
    · rintro ⟨a,ha,b,_,rfl⟩
      exact ⟨D a b,⟨a,ha,b,Submodule.mem_top,rfl⟩,h a b⟩
  have hn := (Submodule.equivMapOfInjective J hJ (gramSpan D U ⊤)).finrank_eq
  unfold surplus localRankB
  rw [hV,hn,hG]

#print axioms surplus_eq_of_injective_target_realization

/-- An unused second line can be deleted uniformly over all first compressions. -/
theorem rank_zero_second_split_preserves_surplus_on_all_first_restrictions
    {A B E : Type} [AddCommGroup A] [Module ℂ A]
    [AddCommGroup B] [Module ℂ B] [FiniteDimensional ℂ B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    (C : A →ₗ[ℂ] B →ₗ[ℂ] E) (b₀ : B) (hb₀ : b₀≠0) (hzero : ∀ a, C a b₀=0) :
    ∃ R : Submodule ℂ B, Module.finrank ℂ R+1=Module.finrank ℂ B ∧
      ∀ U : Submodule ℂ A, surplus ((LinearMap.domRestrict' R).comp C) U=surplus C U := by
  let L := Submodule.span ℂ ({b₀} : Set B)
  obtain ⟨R,hComp⟩ := Submodule.exists_isCompl L
  have hDim := Submodule.finrank_add_eq_of_isCompl hComp
  have hL : Module.finrank ℂ L=1 := finrank_span_singleton hb₀
  have hz (a : A) (b : B) (hb : b ∈ L) : C a b=0 := by
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hb
    rw [map_smul,hzero,smul_zero]
  have hG (U : Submodule ℂ A) : gramSpan C U L=⊥ := by
    refine le_antisymm (Submodule.span_le.mpr ?_) bot_le
    rintro _ ⟨a,_,b,hb,rfl⟩
    rw [hz a b hb]
    exact Submodule.zero_mem _
  have hD : Disjoint (gramSpan C ⊤ R) (gramSpan C ⊤ L) := by rw [hG]; exact disjoint_bot_right
  refine ⟨R,by omega,?_⟩
  intro U
  obtain ⟨hg,hl⟩ := disjoint_second_split_actual_compressed_ranks_add C R L hComp.symm hD U
  let F := (LinearMap.domRestrict' L).comp C
  have hGF : gramSpan F U ⊤=⊥ := by
    refine le_antisymm (Submodule.span_le.mpr ?_) bot_le
    rintro _ ⟨a,_,b,_,rfl⟩
    change C a b ∈ (⊥ : Submodule ℂ E)
    rw [hz a b b.2]
    exact Submodule.zero_mem _
  have hZF : zeroFiber F U=⊤ := by
    refine le_antisymm le_top (fun b _ => ?_)
    exact mem_zeroFiber.mpr fun a _ => hz a b b.2
  have hLF : localRankB F U=0 := by
    unfold localRankB
    rw [hZF,finrank_top,Nat.sub_self]
  change _=_+Module.finrank ℂ (gramSpan F U ⊤) at hg
  change _=_+localRankB F U at hl
  rw [hGF,finrank_bot,add_zero] at hg
  rw [hLF,add_zero] at hl
  unfold surplus
  rw [hg,hl]

#print axioms rank_zero_second_split_preserves_surplus_on_all_first_restrictions

/-- Any positive-surplus crossed Gram with no second slices of rank at
most one has the exact local geometric descent after trimming its target
to the actual full Gram span. No first-support quotient is needed. -/
theorem positive_surplus_compression_step_of_large_slices
    {A B E E' : Type}
    [AddCommGroup A] [Module ℂ A] [FiniteDimensional ℂ A]
    [AddCommGroup B] [Module ℂ B] [FiniteDimensional ℂ B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup E'] [InnerProductSpace ℂ E']
    (C : A →ₗ[ℂ] B →ₗ[ℂ] E) (Cp : A → B → E')
    (g : CrossGram (fun a b => C a b) Cp)
    (hs : 0<surplus C ⊤)
    (htwo : ∀ b : B, b≠0 → 2≤Module.finrank ℂ (LinearMap.range (C.flip b))) :
    ∃ U : Submodule ℂ A, CompressionStep (Module.finrank ℂ A) (surplus C ⊤)
      (Module.finrank ℂ U) (surplus C U) := by
  let S := gramSpan C ⊤ ⊤
  have hE (a : A) (b : B) : C a b ∈ S :=
    Submodule.subset_span ⟨a,Submodule.mem_top,b,Submodule.mem_top,rfl⟩
  let D : A →ₗ[ℂ] B →ₗ[ℂ] S := (LinearMap.llcomp ℂ _ _ _ S.orthogonalProjection.toLinearMap).comp C
  have hD (a : A) (b : B) : (D a b:E)=C a b := by
    change S.orthogonalProjectionFn (C a b)=C a b
    apply Submodule.eq_orthogonalProjectionFn_of_mem_of_inner_eq_zero (hE a b)
    intro w hw
    simp
  have gD : CrossGram (fun a b => D a b) Cp := by
    intro a x b y
    change ⟪Cp a b,Cp x y⟫_ℂ=⟪(D x b:E),(D a y:E)⟫_ℂ
    simpa only [hD] using g a x b y
  have hSurf := surplus_eq_of_injective_target_realization C D S.subtype Subtype.val_injective hD
  have hV : zeroFiber C ⊤=⊥ := by
    refine le_antisymm ?_ bot_le
    intro b hb
    rw [Submodule.mem_bot]
    by_contra hne
    have H := htwo b hne
    have hT : C.flip b=0 := by
      ext a
      exact mem_zeroFiber.mp hb a Submodule.mem_top
    rw [hT,LinearMap.range_zero,finrank_bot] at H
    omega
  have hB : 0<Module.finrank ℂ B := by
    by_contra hh
    have hn : Module.finrank ℂ B=0 := Nat.eq_zero_of_not_pos hh
    haveI := Module.finrank_zero_iff.mp hn
    have hS : S=⊥ := by
      refine le_antisymm (Submodule.span_le.mpr ?_) bot_le
      rintro _ ⟨a,_,b,_,rfl⟩
      rw [Subsingleton.elim b 0,map_zero]
      exact Submodule.zero_mem _
    unfold surplus at hs
    change 0 < Module.finrank ℂ S - _ at hs
    rw [hS,finrank_bot,Nat.zero_sub] at hs
    omega
  obtain ⟨b,hb⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hB
  have hA : 2≤Module.finrank ℂ A :=
    (htwo b hb).trans (LinearMap.finrank_range_le (C.flip b))
  have hTwo (b : B) (hb : b≠0) : 2≤Module.finrank ℂ (LinearMap.range (D.flip b)) := by
    have hmap : (LinearMap.range (D.flip b)).map S.subtype=LinearMap.range (C.flip b) := by
      rw [←LinearMap.range_comp]
      congr 1
      ext a
      exact hD a b
    have hm := (Submodule.equivMapOfInjective S.subtype Subtype.val_injective
      (LinearMap.range (D.flip b))).finrank_eq
    rw [hmap] at hm
    exact hm.symm ▸ htwo b hb
  have hDim : Module.finrank ℂ S=Module.finrank ℂ B+surplus C ⊤ := by
    unfold surplus localRankB at hs ⊢
    rw [hV,finrank_bot,Nat.sub_zero] at hs ⊢
    change Module.finrank ℂ S=Module.finrank ℂ B+(Module.finrank ℂ S-Module.finrank ℂ B)
    change 0<Module.finrank ℂ S-Module.finrank ℂ B at hs
    omega
  obtain ⟨U,hU⟩ := actual_single_core_geometric_compression_step D Cp gD (surplus C ⊤)
    hs hDim hA hB hTwo
  rw [hSurf U] at hU
  exact ⟨U,hU⟩

#print axioms positive_surplus_compression_step_of_large_slices

/-- The manuscript's descent lemma on an arbitrary crossed Gram:
choose a no-small-slice remainder by induction on the second dimension.
Every deletion preserves all first-compression surpluses exactly. -/
theorem actual_positive_surplus_first_compression_step
    {A B E E' : Type}
    [AddCommGroup A] [Module ℂ A] [FiniteDimensional ℂ A]
    [AddCommGroup B] [Module ℂ B] [FiniteDimensional ℂ B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup E'] [InnerProductSpace ℂ E']
    (C : A →ₗ[ℂ] B →ₗ[ℂ] E) (Cp : A → B → E')
    (g : CrossGram (fun a b => C a b) Cp)
    (hs : 0<surplus C ⊤) :
    ∃ U : Submodule ℂ A, CompressionStep (Module.finrank ℂ A) (surplus C ⊤)
      (Module.finrank ℂ U) (surplus C U) := by
  suffices H : ∀ n (Y : Type) [AddCommGroup Y] [Module ℂ Y] [FiniteDimensional ℂ Y]
      (D : A →ₗ[ℂ] Y →ₗ[ℂ] E) (Dp : A → Y → E'),
      CrossGram (fun a b => D a b) Dp → Module.finrank ℂ Y=n → 0<surplus D ⊤ →
      ∃ U : Submodule ℂ A, CompressionStep (Module.finrank ℂ A) (surplus D ⊤)
        (Module.finrank ℂ U) (surplus D U) from
    H _ B C Cp g rfl hs
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro Y _ _ _ D Dp gD hDim hS
    by_cases ht : ∀ b : Y, b≠0 → 2≤Module.finrank ℂ (LinearMap.range (D.flip b))
    · exact positive_surplus_compression_step_of_large_slices D Dp gD hS ht
    push_neg at ht
    obtain ⟨b,hb,hr⟩ := ht
    have split : ∃ R : Submodule ℂ Y, Module.finrank ℂ R+1=Module.finrank ℂ Y ∧
        ∀ U : Submodule ℂ A, surplus ((LinearMap.domRestrict' R).comp D) U=surplus D U := by
      by_cases h0 : Module.finrank ℂ (LinearMap.range (D.flip b))=0
      · have hz := LinearMap.range_eq_bot.mp (Submodule.finrank_eq_zero.mp h0)
        exact rank_zero_second_split_preserves_surplus_on_all_first_restrictions D b hb
          (fun a => DFunLike.congr_fun hz a)
      · have h1 : Module.finrank ℂ (LinearMap.range (D.flip b))=1 := by omega
        exact rank_one_second_split_preserves_surplus_on_all_first_restrictions D Dp gD b h1
    obtain ⟨R,hR,heq⟩ := split
    let F := (LinearMap.domRestrict' R).comp D
    have gF : CrossGram (fun a b => F a b) (fun a b => Dp a b) := fun a x b y => gD a x b y
    have hp : 0<surplus F ⊤ := by rw [heq]; exact hS
    obtain ⟨U,hU⟩ := ih (Module.finrank ℂ R) (by omega) R F (fun a b => Dp a b) gF rfl hp
    rw [heq,heq] at hU
    exact ⟨U,hU⟩

#print axioms actual_positive_surplus_first_compression_step

/-- A first compression simply transports its later first subspaces
through the actual inclusion; the second kernel and Gram span agree. -/
theorem surplus_first_restriction_eq_of_map
    {A B E : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B] [FiniteDimensional ℂ B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    (C : A →ₗ[ℂ] B →ₗ[ℂ] E) (U : Submodule ℂ A) (W : Submodule ℂ U) :
    surplus (C.comp U.subtype) W=surplus C (W.map U.subtype) := by
  have hV : zeroFiber (C.comp U.subtype) W=zeroFiber C (W.map U.subtype) := by
    ext b
    rw [mem_zeroFiber,mem_zeroFiber]
    constructor
    · rintro H _ ⟨x,hx,rfl⟩
      exact H x hx
    · intro H x hx
      exact H x ⟨x,hx,rfl⟩
  have hG : gramSpan (C.comp U.subtype) W ⊤=gramSpan C (W.map U.subtype) ⊤ := by
    refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
    · rintro _ ⟨a,ha,b,_,rfl⟩
      exact Submodule.subset_span ⟨a,⟨a,ha,rfl⟩,b,Submodule.mem_top,rfl⟩
    · rintro _ ⟨a,⟨x,hx,rfl⟩,b,_,rfl⟩
      exact Submodule.subset_span ⟨x,hx,b,Submodule.mem_top,rfl⟩
  unfold surplus localRankB
  rw [hV,hG]

/-- The original descent lemma on every actual first compression. -/
theorem actual_positive_surplus_step_on_first_subspace
    {A B E E' : Type}
    [AddCommGroup A] [Module ℂ A] [FiniteDimensional ℂ A]
    [AddCommGroup B] [Module ℂ B] [FiniteDimensional ℂ B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup E'] [InnerProductSpace ℂ E']
    (C : A →ₗ[ℂ] B →ₗ[ℂ] E) (Cp : A → B → E')
    (g : CrossGram (fun a b => C a b) Cp)
    (U : Submodule ℂ A) (hs : 0<surplus C U) :
    ∃ V : Submodule ℂ A, V≤U ∧ CompressionStep (Module.finrank ℂ U) (surplus C U)
      (Module.finrank ℂ V) (surplus C V) := by
  let D := C.comp U.subtype
  have gD : CrossGram (fun (a : U) b => D a b) (fun a b => Cp a b) := fun a x b y => g a x b y
  have htop : (⊤ : Submodule ℂ U).map U.subtype=U := by simp
  have hS : 0<surplus D ⊤ := by
    change 0<surplus (C.comp U.subtype) ⊤
    rw [surplus_first_restriction_eq_of_map,htop]
    exact hs
  obtain ⟨W,hW⟩ := actual_positive_surplus_first_compression_step D _ gD hS
  have hn := (Submodule.equivMapOfInjective U.subtype Subtype.val_injective W).finrank_eq
  refine ⟨W.map U.subtype,fun a ⟨u,_,he⟩ => he ▸ u.2,?_⟩
  change CompressionStep _ (surplus (C.comp U.subtype) ⊤) _ (surplus (C.comp U.subtype) W) at hW
  rw [surplus_first_restriction_eq_of_map,htop,surplus_first_restriction_eq_of_map,hn] at hW
  exact hW

#print axioms surplus_first_restriction_eq_of_map
#print axioms actual_positive_surplus_step_on_first_subspace

end PPTRank
