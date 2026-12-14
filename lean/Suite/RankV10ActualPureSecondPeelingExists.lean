import Suite.RankV10ActualPureSecondPeelingPacket
namespace PPTRank
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 3000000

theorem actual_prescribed_zero_second_complement_preserves_surplus
    {A B E : Type} [AddCommGroup A] [Module ℂ A]
    [AddCommGroup B] [Module ℂ B] [FiniteDimensional ℂ B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    (C : A →ₗ[ℂ] B →ₗ[ℂ] E) (b₀ : B) (hb₀ : b₀≠0) (hzero : ∀ a, C a b₀=0) :
    ∀ R : Submodule ℂ B,IsCompl (Submodule.span ℂ ({b₀}:Set B)) R →
      ∀ U : Submodule ℂ A, surplus ((LinearMap.domRestrict' R).comp C) U=surplus C U := by
  intro R hComp
  let L := Submodule.span ℂ ({b₀} : Set B)
  have hz (a : A) (b : B) (hb : b ∈ L) : C a b=0 := by
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hb
    rw [map_smul,hzero,smul_zero]
  have hG (U : Submodule ℂ A) : gramSpan C U L=⊥ := by
    refine le_antisymm (Submodule.span_le.mpr ?_) bot_le
    rintro _ ⟨a,_,b,hb,rfl⟩
    rw [hz a b hb]
    exact Submodule.zero_mem _
  have hD : Disjoint (gramSpan C ⊤ R) (gramSpan C ⊤ L) := by rw [hG]; exact disjoint_bot_right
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


/-- All ordinary peeled second lines really coexist as a finite pure
family in the original second space; no coordinate token is lost when
iterating the peel. -/
theorem actual_pure_second_peeling_packet_exists
    {A B E E' : Type}
    [AddCommGroup A] [Module ℂ A] [FiniteDimensional ℂ A]
    [AddCommGroup B] [Module ℂ B] [FiniteDimensional ℂ B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup E'] [InnerProductSpace ℂ E'] [FiniteDimensional ℂ E']
    (C : A→ₗ[ℂ] B→ₗ[ℂ] E) (Cp : A→B→E')
    (g : CrossGram (fun a b => C a b) Cp) :
    Nonempty (ActualPureSecondPeeling C) := by
  classical
  suffices H : ∀ n (Y : Type) [AddCommGroup Y] [Module ℂ Y] [FiniteDimensional ℂ Y]
      (D : A→ₗ[ℂ] Y→ₗ[ℂ] E) (Dp : A→Y→E'),
      CrossGram (fun a b => D a b) Dp → Module.finrank ℂ Y=n →
      Nonempty (ActualPureSecondPeeling D) from H _ B C Cp g rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro Y _ _ _ D Dp gD hDim
    by_cases ht : ∀ b : Y,b≠0→2≤Module.finrank ℂ (LinearMap.range (D.flip b))
    · exact actual_pure_second_peeling_trivial D ht
    push_neg at ht
    obtain ⟨b,hb,hr⟩ := ht
    by_cases h0 : Module.finrank ℂ (LinearMap.range (D.flip b))=0
    · have hz := LinearMap.range_eq_bot.mp (Submodule.finrank_eq_zero.mp h0)
      have zero (a : A) : D a b=0 := DFunLike.congr_fun hz a
      let L := Submodule.span ℂ ({b}:Set Y)
      obtain ⟨R,hR⟩ := Submodule.exists_isCompl L
      have hd := Submodule.finrank_add_eq_of_isCompl hR
      have hL : Module.finrank ℂ L=1 := finrank_span_singleton hb
      let q := R.linearProjOfIsCompl L hR.symm
      let F := (LinearMap.domRestrict' R).comp D
      have gF : CrossGram (fun a b => F a b) (fun a b => Dp a b) := fun a x b y => gD a x b y
      obtain ⟨old⟩ := ih (Module.finrank ℂ R) (by omega) R F (fun a b => Dp a b) gF rfl
      have ex (a : A) (y : Y) : D a y=D a (q y)+(∑ i : Empty,(0:E)) := by
        have H : (L.linearProjOfIsCompl R hR y:Y)+(q y:Y)=y :=
          Submodule.linear_proj_add_linearProjOfIsCompl_eq_self hR y
        have hz' : D a (L.linearProjOfIsCompl R hR y)=0 := by
          obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp (L.linearProjOfIsCompl R hR y).2
          rw [←hc,map_smul,zero,smul_zero]
        calc
          D a y = D a (q y) := by nth_rewrite 1 [←H]; rw [map_add,hz',zero_add]
          _ = _ := by simp
      exact actual_pure_second_peeling_lift_extra D R F (fun _ _ => rfl) q
        (Submodule.linearProjOfIsCompl_apply_left hR.symm)
        (X:=Empty) Empty.elim Empty.elim Empty.elim Empty.elim
        (fun _ i => nomatch i) (fun i => nomatch i) (fun i => nomatch i) (fun i => nomatch i)
        (fun i => nomatch i) (fun i => nomatch i) (fun i => nomatch i) (fun i => nomatch i)
        (fun a y => by simpa using ex a y)
        (actual_prescribed_zero_second_complement_preserves_surplus D b hb zero R hR) old
    · have h1 : Module.finrank ℂ (LinearMap.range (D.flip b))=1 := by omega
      obtain ⟨v,l,r,hv,hl,hr0,hOld,hRow,hKer,hd,hKeep⟩ :=
        actual_rank_one_second_peel_has_normalized_pure_record D Dp gD b h1
      let R := LinearMap.ker r
      let q : Y→ₗ[ℂ] R := (LinearMap.id-r.smulRight b).codRestrict R hKer
      let F := (LinearMap.domRestrict' R).comp D
      have gF : CrossGram (fun a b => F a b) (fun a b => Dp a b) := fun a x b y => gD a x b y
      obtain ⟨old⟩ := ih (Module.finrank ℂ R) (by change Module.finrank ℂ R+1=Module.finrank ℂ Y at hd; omega)
        R F (fun a b => Dp a b) gF rfl
      have hq (y : R) : q y=y := by
        apply Subtype.ext
        change (y:Y)-r y • b=y
        have H : r y=0 := y.2
        rw [H,zero_smul,sub_zero]
      have hqb : q b=0 := by
        apply Subtype.ext
        change b-r b • b=0
        rw [hr0,one_smul,sub_self]
      apply actual_pure_second_peeling_lift_extra D R F (fun _ _ => rfl) q hq
        (X:=Unit) (fun _ => b) (fun _ => r) (fun _ => l) (fun _ => v)
        (fun a _ => hOld a) (fun _ => hl) (fun _ => hv)
      · intro i j H
        exact (H (Subsingleton.elim _ _)).elim
      · intro i a y
        rw [hRow]
        change l a*(r y)=0
        rw [show r y=0 from y.2,mul_zero]
      · intro i j
        simp [hr0,Subsingleton.elim i j]
      · intro i y
        exact y.2
      · intro i
        exact hqb
      · intro a y
        rw [Fintype.sum_unique]
        change D a y=D a (y-r y • b)+r y • D a b
        rw [map_sub,map_smul,sub_add_cancel]
      · exact hKeep
      · exact old

#print axioms actual_pure_second_peeling_packet_exists
end PPTRank
