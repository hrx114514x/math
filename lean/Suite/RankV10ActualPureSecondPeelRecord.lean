import Suite.RankV10ActualRetainedSecondPeeling
import Suite.RankV10RankOneProduct
namespace PPTRank
open scoped InnerProductSpace
set_option maxHeartbeats 1600000

/-- A single peeled rank-one second direction keeps its actual normalized
pure functional, original column, and orthogonality to the true
complement, in addition to the exact surplus balance. -/
theorem actual_rank_one_second_peel_has_normalized_pure_record
    {A B E E' : Type}
    [AddCommGroup A] [Module ℂ A] [FiniteDimensional ℂ A]
    [AddCommGroup B] [Module ℂ B] [FiniteDimensional ℂ B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup E'] [InnerProductSpace ℂ E'] [FiniteDimensional ℂ E']
    (C : A→ₗ[ℂ] B→ₗ[ℂ] E) (Cp : A→B→E')
    (g : CrossGram (fun a b => C a b) Cp)
    (b₀ : B) (rankOne : Module.finrank ℂ (LinearMap.range (C.flip b₀))=1) :
    ∃ (v : E) (l : A→ₗ[ℂ] ℂ) (r : B→ₗ[ℂ] ℂ),
      ‖v‖=1 ∧ l≠0 ∧ r b₀=1 ∧
      (∀ a,C a b₀=l a • v) ∧
      (∀ a b,⟪v,C a b⟫_ℂ=l a*r b) ∧
      (∀ b,b-r b • b₀∈LinearMap.ker r) ∧
      Module.finrank ℂ (LinearMap.ker r)+1=Module.finrank ℂ B ∧
      ∀ U : Submodule ℂ A,
        surplus ((LinearMap.domRestrict' (LinearMap.ker r)).comp C) U=surplus C U := by
  classical
  let T := C.flip b₀
  have hne : LinearMap.range T≠⊥ := by
    intro H
    change Module.finrank ℂ (LinearMap.range T)=1 at rankOne
    rw [H,finrank_bot] at rankOne
    omega
  obtain ⟨_,⟨a₀,rfl⟩,ha₀⟩ := (Submodule.ne_bot_iff _).mp hne
  let v₀ := T a₀
  have hv₀ : v₀≠0 := ha₀
  let s : ℝ := ‖v₀‖⁻¹
  let v : E := (s:ℂ) • v₀
  have hv : ‖v‖=1 := by
    change ‖s • v₀‖=1
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (norm_nonneg v₀))]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv₀)
  have hvv : ⟪v,v⟫_ℂ=1 := by rw [inner_self_eq_norm_sq_to_K,hv]; norm_num
  let l : A→ₗ[ℂ] ℂ := (innerSL ℂ v).toLinearMap.comp T
  let u₀ : LinearMap.range T := ⟨v₀,⟨a₀,rfl⟩⟩
  have hu₀ : u₀≠0 := fun H => hv₀ (congrArg Subtype.val H)
  have old (a : A) : C a b₀=l a • v := by
    obtain ⟨c,hc⟩ := (finrank_eq_one_iff_of_nonzero' u₀ hu₀).mp rankOne
      (⟨T a,⟨a,rfl⟩⟩ : LinearMap.range T)
    have HC : c • v₀=T a := congrArg Subtype.val hc
    have hs : (s:ℂ)≠0 := by exact_mod_cast inv_ne_zero (norm_ne_zero_iff.mpr hv₀)
    have H : ((s:ℂ)⁻¹*c) • v=T a := by
      change ((s:ℂ)⁻¹*c) • ((s:ℂ) • v₀)=T a
      rw [smul_smul,mul_right_comm,inv_mul_cancel₀ hs,one_mul]
      exact HC
    have hl : l a=(s:ℂ)⁻¹*c := by
      change ⟪v,T a⟫_ℂ=_
      rw [←H,inner_smul_right,hvv,mul_one]
    exact H.symm.trans (by rw [hl])
  have hla : l a₀≠0 := by
    intro H
    exact hv₀ (by simpa only [H,zero_smul] using old a₀)
  let r : B→ₗ[ℂ] ℂ := (l a₀)⁻¹ • ((innerSL ℂ v).toLinearMap.comp (C a₀))
  have hr₀ : r b₀=1 := inv_mul_cancel₀ hla
  have row (a : A) (b : B) : ⟪v,C a b⟫_ℂ=l a*r b := by
    let c := l a/(l a₀)
    have hc : c*l a₀=l a := div_mul_cancel₀ _ hla
    have hz : C (a-c • a₀) b₀=0 := by
      rw [map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply,old a,old a₀]
      change l a • v-c • (l a₀ • v)=0
      calc
        _ = l a • v-(c*l a₀) • v := by
          exact congrArg (fun x : E => l a • v - x) (smul_smul c (l a₀) v)
        _ = 0 := by rw [hc,sub_self]
    have hh := (orthog_of_product_zero g hz a₀ b).1
    rw [old a₀,inner_smul_right] at hh
    have ho : ⟪C (a-c • a₀) b,v⟫_ℂ=0 := (mul_eq_zero.mp hh).resolve_left hla
    have H : ⟪v,C (a-c • a₀) b⟫_ℂ=0 := by rw [←inner_conj_symm,ho,map_zero]
    rw [map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply,inner_sub_right,inner_smul_right,sub_eq_zero] at H
    change ⟪v,C a b⟫_ℂ=l a*((l a₀)⁻¹*⟪v,C a₀ b⟫_ℂ)
    rw [H]
    dsimp only [c]
    rw [div_eq_mul_inv,mul_assoc]
  let R := LinearMap.ker r
  let L := Submodule.span ℂ ({b₀}:Set B)
  have hb₀ : b₀≠0 := fun H => zero_ne_one (by simpa only [H,map_zero] using hr₀)
  have hL : Module.finrank ℂ L=1 := finrank_span_singleton hb₀
  have hr : r≠0 := fun H => zero_ne_one (by simpa only [H,LinearMap.zero_apply] using hr₀)
  have hd : Module.finrank ℂ R+1=Module.finrank ℂ B :=
    Module.Dual.finrank_ker_add_one_of_ne_zero hr
  have hComp : IsCompl R L := by
    apply (Submodule.isCompl_iff_disjoint R L (by omega)).2
    rw [Submodule.disjoint_def]
    rintro x hx hs
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hs
    change r (c • b₀)=0 at hx
    rw [map_smul,hr₀,smul_eq_mul,mul_one] at hx
    rw [hx,zero_smul]
  have hR (b : B) : b-r b • b₀∈R := by
    apply LinearMap.mem_ker.mpr
    rw [map_sub,map_smul,hr₀,smul_eq_mul,mul_one,sub_self]
  have hOrth : Disjoint (gramSpan C ⊤ R) (gramSpan C ⊤ L) := by
    let k := (innerSL ℂ v).toLinearMap
    have h₁ : gramSpan C ⊤ R≤LinearMap.ker k := by
      apply Submodule.span_le.mpr
      rintro _ ⟨a,_,b,hb,rfl⟩
      change ⟪v,C a b⟫_ℂ=0
      rw [row,LinearMap.mem_ker.mp hb,mul_zero]
    have h₂ : gramSpan C ⊤ L≤Submodule.span ℂ {v} := by
      apply Submodule.span_le.mpr
      rintro _ ⟨a,_,b,hb,rfl⟩
      obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hb
      rw [map_smul,old]
      exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
    refine Disjoint.mono h₁ h₂ ?_
    rw [Submodule.disjoint_def]
    rintro z hz hz'
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hz'
    change ⟪v,c • v⟫_ℂ=0 at hz
    rw [inner_smul_right,hvv,mul_one] at hz
    rw [hz,zero_smul]
  refine ⟨v,l,r,hv,(fun H => hla (by rw [H,LinearMap.zero_apply])),hr₀,old,row,hR,hd,?_⟩
  intro U
  obtain ⟨hg,hl⟩ := disjoint_second_split_actual_compressed_ranks_add C R L hComp hOrth U
  let F := (LinearMap.domRestrict' L).comp C
  have hG : gramSpan F U ⊤ ≤ Submodule.span ℂ {v} := by
    apply Submodule.span_le.mpr
    rintro _ ⟨a,_,b,_,rfl⟩
    obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp b.2
    change C a (b:B)∈_
    rw [←hc,map_smul,old]
    exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  have hGdim : Module.finrank ℂ (gramSpan F U ⊤)≤1 := by
    have hv0 : v≠0 := fun H => zero_ne_one (by simpa only [H,norm_zero] using hv)
    exact (Submodule.finrank_mono hG).trans_eq (finrank_span_singleton hv0)
  have hLo := local_rank_le_gram_rank
    (compressed_local_rank_bound_from_crossgram F (fun a b => Cp a b) (fun a z b y => g a z b y)) U
  have hEq : Module.finrank ℂ (gramSpan F U ⊤)=localRankB F U := by
    by_cases hz : localRankB F U=0
    · have hZ : zeroFiber F U=⊤ := by
        apply Submodule.eq_top_of_finrank_eq
        have H := Submodule.finrank_le (zeroFiber F U)
        unfold localRankB at hz
        omega
      have hbot : gramSpan F U ⊤=⊥ := by
        refine le_antisymm ?_ bot_le
        apply Submodule.span_le.mpr
        rintro _ ⟨a,ha,b,_,rfl⟩
        have H : b∈zeroFiber F U := hZ.symm ▸ Submodule.mem_top
        rw [mem_zeroFiber.mp H a ha]
        exact Submodule.zero_mem _
      rw [hbot,finrank_bot,hz]
    · omega
  change _=_+Module.finrank ℂ (gramSpan F U ⊤) at hg
  change _=_+localRankB F U at hl
  unfold surplus
  change Module.finrank ℂ (gramSpan ((LinearMap.domRestrict' R).comp C) U ⊤) -
    localRankB ((LinearMap.domRestrict' R).comp C) U = _
  rw [hg,hl,hEq,Nat.add_sub_add_right]

#print axioms actual_rank_one_second_peel_has_normalized_pure_record
end PPTRank
