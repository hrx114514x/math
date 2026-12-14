import Suite.RankV10ActualPureSecondPeelingPacket
import Suite.RankV10RetainedCorePullbackSharpStop
namespace PPTRank
open scoped InnerProductSpace
set_option maxHeartbeats 2600000

/-- Construct the literal retained core after second peeling, deleting
only invisible first directions and unused output directions. This does
not assert the later external-class bound on its effective first rank. -/
theorem actual_effective_retained_core_of_pure_packet
    {A B E E' : Type}
    [NormedAddCommGroup A] [NormedSpace ℂ A] [FiniteDimensional ℂ A]
    [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup E'] [InnerProductSpace ℂ E'] [FiniteDimensional ℂ E']
    (C : A→ₗ[ℂ] B→ₗ[ℂ] E) (Cp : A→ₛₗ[starRingEnd ℂ] B→ₗ[ℂ] E')
    (g : CrossGram (fun a b => C a b) (fun a b => Cp a b))
    (P : ActualPureSecondPeeling C) :
    let R := P.retained
    ∃ (T : Submodule ℂ A) (S : Submodule ℂ E)
      (f : A→ₗ[ℂ] T) (D : T→ₗ[ℂ] R→ₗ[ℂ] S) (Dp : T→ₛₗ[starRingEnd ℂ] R→ₗ[ℂ] E'),
      Function.Surjective f ∧
      (∀ a (b : R),(D (f a) b:E)=C a b) ∧
      CrossGram (fun a b => D a b) (fun a b => Dp a b) ∧
      (∀ a,(∀ b,D a b=0)→a=0) ∧
      (∀ b,(∀ a,D a b=0)→b=0) ∧
      (∀ b : R,b≠0→2≤Module.finrank ℂ (LinearMap.range (D.flip b))) ∧
      gramSpan D ⊤ ⊤=⊤ ∧
      (∀ V : Submodule ℂ T,surplus C (V.comap f)=surplus D V) ∧
      Module.finrank ℂ S=Module.finrank ℂ R+surplus C ⊤ := by
  classical
  let R := P.retained
  have hR := P.preserve
  have hTwo := P.retained_large
  let F := (LinearMap.domRestrict' R).comp C
  let N : Submodule ℂ A := ⨅ r : R,LinearMap.ker (F.flip r)
  obtain ⟨T,hNT⟩ := Submodule.exists_isCompl N
  let f := T.linearProjOfIsCompl N hNT.symm
  let n := N.linearProjOfIsCompl T hNT
  have hf : Function.Surjective f := Submodule.linearProjOfIsCompl_surjective hNT.symm
  let G : T→ₗ[ℂ] R→ₗ[ℂ] E := F.comp T.subtype
  have hg (a : A) (b : R) : F a b=G (f a) b := by
    have hsum : ((f a : T):A)+(n a:A)=a :=
      Submodule.linear_proj_add_linearProjOfIsCompl_eq_self hNT.symm a
    have hn : F (n a) b=0 :=
      ((Submodule.mem_iInf (fun r : R => LinearMap.ker (F.flip r))).mp (n a).2 b)
    calc
      F a b = F (f a) b := by
        nth_rewrite 1 [←hsum]
        rw [map_add,LinearMap.add_apply,hn,add_zero]
      _ = G (f a) b := rfl
  let S := gramSpan G ⊤ ⊤
  have hE (a : T) (b : R) : G a b ∈ S :=
    Submodule.subset_span ⟨a,Submodule.mem_top,b,Submodule.mem_top,rfl⟩
  let D : T→ₗ[ℂ] R→ₗ[ℂ] S := (LinearMap.llcomp ℂ _ _ _ S.orthogonalProjection.toLinearMap).comp G
  have hD (a : T) (b : R) : (D a b:E)=G a b := by
    change S.orthogonalProjectionFn (G a b)=G a b
    exact Submodule.orthogonalProjection_eq_self_iff.mpr (hE a b)
  let Dp : T→ₛₗ[starRingEnd ℂ] R→ₗ[ℂ] E' :=
    ((LinearMap.domRestrict' R).comp Cp).comp T.subtype
  have gD : CrossGram (fun a b => D a b) (fun a b => Dp a b) := by
    intro a z b y
    change ⟪Cp a b,Cp z y⟫_ℂ=⟪(D z b:E),(D a y:E)⟫_ℂ
    rw [hD,hD]
    exact g a z b y
  have hMap (b : R) : (LinearMap.range (D.flip b)).map S.subtype=LinearMap.range (F.flip b) := by
    ext v
    constructor
    · rintro ⟨u,⟨a,rfl⟩,rfl⟩
      exact ⟨a,hD a b |>.symm⟩
    · rintro ⟨a,rfl⟩
      exact ⟨D (f a) b,⟨f a,rfl⟩,(hD _ _).trans (hg _ _).symm⟩
  have hDTwo (b : R) (hb : b≠0) : 2≤Module.finrank ℂ (LinearMap.range (D.flip b)) := by
    have HH := (Submodule.equivMapOfInjective S.subtype S.subtype_injective
      (LinearMap.range (D.flip b))).finrank_eq
    rw [hMap] at HH
    exact HH.symm ▸ hTwo b hb
  have hA (a : T) (ha : ∀ b,D a b=0) : a=0 := by
    have haN : (a:A)∈N := by
      apply (Submodule.mem_iInf (fun r : R => LinearMap.ker (F.flip r))).mpr
      intro b
      apply LinearMap.mem_ker.mpr
      change F (a:A) b=0
      change G a b=0
      rw [←hD a b,ha b,Submodule.coe_zero]
    exact Subtype.ext ((Submodule.disjoint_def.mp hNT.disjoint) _ haN a.2)
  have hB (b : R) (hb : ∀ a,D a b=0) : b=0 := by
    apply Classical.byContradiction
    intro hne
    have H := hDTwo b hne
    have hZ : D.flip b=0 := LinearMap.ext (fun a => hb a)
    rw [hZ,LinearMap.range_zero,finrank_bot] at H
    omega
  have hSpan : gramSpan D ⊤ ⊤=⊤ := by
    have hS : (gramSpan D ⊤ ⊤).map S.subtype=S := by
      unfold S gramSpan
      rw [Submodule.map_span]
      congr 1
      ext v
      constructor
      · rintro ⟨z,⟨a,ha,b,hb,rfl⟩,rfl⟩
        exact ⟨a,ha,b,hb,(hD a b).symm⟩
      · rintro ⟨a,ha,b,hb,rfl⟩
        exact ⟨D a b,⟨a,ha,b,hb,rfl⟩,hD a b⟩
    apply Submodule.map_injective_of_injective S.subtype_injective
    rw [hS,Submodule.map_top,Submodule.range_subtype]
  have hP (V : Submodule ℂ T) : surplus C (V.comap f)=surplus D V := by
    exact ((hR _).symm.trans (actual_core_effective_first_pullbacks_preserve_surplus F G f hf hg V)).trans
      (surplus_eq_of_injective_target_realization G D S.subtype S.subtype_injective hD V).symm
  have hSurp : surplus D ⊤=surplus C ⊤ := by
    have H := hP ⊤
    rw [Submodule.comap_top] at H
    exact H.symm
  have hBzero : zeroFiber D ⊤=⊥ := by
    refine le_antisymm ?_ bot_le
    intro b hb
    rw [Submodule.mem_bot]
    exact hB b fun a => mem_zeroFiber.mp hb a Submodule.mem_top
  have hd := local_rank_le_gram_rank (compressed_local_rank_bound_from_crossgram D _ gD) (⊤ : Submodule ℂ T)
  change Module.finrank ℂ (gramSpan D ⊤ ⊤) -
    (Module.finrank ℂ R - Module.finrank ℂ (zeroFiber D ⊤))=surplus C ⊤ at hSurp
  unfold localRankB at hd
  rw [hSpan,finrank_top,hBzero,finrank_bot,Nat.sub_zero] at hSurp hd
  refine ⟨T,S,f,D,Dp,hf,?_,gD,hA,hB,hDTwo,hSpan,hP,?_⟩
  · intro a b
    rw [hD,←hg]
    rfl
  · change Module.finrank ℂ S=Module.finrank ℂ R+surplus C ⊤
    omega

#print axioms actual_effective_retained_core_of_pure_packet
end PPTRank
