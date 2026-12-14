import Suite.RankV10ActualCommutingOldNormalsOriginalGram
import Suite.RankV10ActualManyNeighborSlopes
import Suite.RankV10ActualLocalProjectedCrossedGramInterpolation
import Suite.RankV10ActualNeighborBinaryPencilNormalCurve
import Suite.RankV10ActualFiniteNeighborParameterGrouping
import Suite.RankV10ActualDistinctNeighborParametersOffLine
import Suite.RankV10ActualNeighborGroupLineCap
import Suite.RankV10ActualCrossedNormalLineProjectiveIncidenceIff
namespace PPTRank
open scoped InnerProductSpace BigOperators Classical
set_option maxHeartbeats 5700000
/-- The actual finite old fibers admit the unprimed local corrections, with every interpolation direction supplied by the actual Gram geometry. -/
theorem actual_old_fiber_has_added_gram_correction
    {A B E E' J : Type*} [Fintype J]
    [AddCommGroup A] [Module ℂ A] [FiniteDimensional ℂ A]
    [AddCommGroup B] [Module ℂ B] [FiniteDimensional ℂ B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup E'] [InnerProductSpace ℂ E'] [FiniteDimensional ℂ E']
    (C : A →ₗ[ℂ] B →ₗ[ℂ] E) (Cp : A → B → E') (g : CrossGram (fun a b => C a b) Cp)
    (hA : Module.finrank ℂ A=3) (hE : Module.finrank ℂ E=Module.finrank ℂ B+1)
    (htwo : ∀ b : B, b≠0 → 2≤Module.finrank ℂ (LinearMap.range (C.flip b)))
    (x : J → A) (hx : ∀ i,x i≠0)
    (hx' : ∀ i j, i≠j → x j∉Submodule.span ℂ {x i})
    (_hPair : ∀ i j, i≠j → LinearIndependent ℂ (![x i,x j] : Fin 2 → A))
    (hK : ∀ i, LinearMap.ker (C (x i))≠⊥)
    (hSmall : ∀ i, Module.finrank ℂ (LinearMap.ker (C (x i)))<Module.finrank ℂ B)
    (hLineMass : ∀ P : Submodule ℂ A, Module.finrank ℂ P=2 →
      (∑ i, if x i∈P then Module.finrank ℂ (LinearMap.ker (C (x i))) else 0)≤Module.finrank ℂ B)
    (hCross : ∀ i j, i≠j → Module.finrank ℂ (LinearMap.range
       ((gramSpan C ⊤ (LinearMap.ker (C (x j)))).orthogonalProjection.toLinearMap.comp
        (gramSpan C ⊤ (LinearMap.ker (C (x i)))).subtype))≤1)
    (hCount : (∑ i, (Module.finrank ℂ (gramSpan C ⊤ (LinearMap.ker (C (x i))))).choose 2)=
      (Module.finrank ℂ E).choose 2)
    (D : B→ₗ[ℂ] E) (Dp : B→E')
    (mix : ∀ v w a, ⟪D v,C a w⟫_ℂ=⟪Cp a v,Dp w⟫_ℂ)
    (hD : ∀ j b, b∈LinearMap.ker (C (x j)) →
      D b∈gramSpan C ⊤ (LinearMap.ker (C (x j))))
    (hDp : ∀ j b, b∈LinearMap.ker (C (x j)) →
      Dp b∈Submodule.span ℂ {z | ∃ a c, c∈LinearMap.ker (C (x j)) ∧ z=Cp a c})
    (strict : let L (j : J) := gramSpan C ⊤ (LinearMap.ker (C (x j)))
      ∀ i j, i≠j → ‖(L j).orthogonalProjection.comp (L i).subtypeL‖<1)
    (i : J) :
    ∃ a : A, ∀ b∈LinearMap.ker (C (x i)), D b=C a b := by
  classical
  let L (j : J) := gramSpan C ⊤ (LinearMap.ker (C (x j)))
  let k (j : J) := Module.finrank ℂ (LinearMap.ker (C (x j)))
  let n := Module.finrank ℂ B
  have hDim (j : J) : Module.finrank ℂ (L j)=k j+1 := by
    obtain ⟨e,he⟩ := actual_old_label_extends_to_first_basis_coordinate hA (x j) (hx j)
    have K := three_by_n_zero_component_image_dimension C Cp g e hE htwo (by rw [he]; exact hK j)
    rw [he] at K
    exact K
  have hPos (j : J) : 0<k j := by
    letI : Nontrivial (LinearMap.ker (C (x j))) := Submodule.nontrivial_iff_ne_bot.mpr (hK j)
    exact Module.finrank_pos
  have hWeight (j : J) : 1<Module.finrank ℂ (L j) := by rw [hDim]; have h := hPos j; omega


  let K := LinearMap.ker (C (x i))
  let N := {j : J // actualGramNeighbor L i j}
  obtain ⟨e,s,u,t,U,V,w,he,hu,ht,hUV,hInj,hV,hker,hCurve⟩ :=
    actual_old_neighbor_binary_pencil_and_normal_curve C Cp g hA hE htwo x hx hx' hK i
  have hline (r : ℂ) :
      (∑ j : {j : N // t j=r}, ((Module.finrank ℂ (L j.1.1):ℝ)-1))
        ≤ (Module.finrank ℂ E:ℝ)-(Module.finrank ℂ (L i):ℝ) := by
    let K := {j : N // t j=r}
    let D := e 1+r • (e 2+s • e 1)
    let P := Submodule.span ℂ ({e 0,D}:Set A)
    let f : K ↪ J := ⟨fun j => j.1.1,fun _ _ H => Subtype.ext (Subtype.ext H)⟩
    have hi : x i∈P := by rw [←he]; exact Submodule.subset_span (by simp)
    have hGroup (j : K) : x (f j)∈P := by
      have hp : t j.1=r := j.2
      change x j.1.1∈P
      rw [ht j.1,hp]
      exact P.add_mem (P.smul_mem _ (Submodule.subset_span (by simp)))
        (P.smul_mem _ (Submodule.subset_span (by simp [D])))
    have hm := actual_neighbor_group_weight_le_line_cap_minus_pivot x k n i P hi f
      (fun j => Ne.symm j.1.2.1) hGroup (hLineMass P
        (actual_sheared_neighbor_direction_plane_rank_two e s (r)))
    have H : (∑ j : K, (k (f j):ℝ))+(k i:ℝ)≤(n:ℝ) := by exact_mod_cast hm
    have Hcast (j : J) : (Module.finrank ℂ (L j):ℝ)-1=(k j:ℝ) := by rw [hDim]; push_cast; ring
    have Ecast : (Module.finrank ℂ E:ℝ)-(Module.finrank ℂ (L i):ℝ)=(n:ℝ)-(k i:ℝ) := by
      rw [hE,hDim]
      push_cast
      change (n:ℝ)+1-((k i:ℝ)+1)=(n:ℝ)-(k i:ℝ)
      ring
    change (∑ j : K, ((Module.finrank ℂ (L (f j)):ℝ)-1))≤_
    simp only [Hcast,Ecast]
    exact le_sub_iff_add_le.mpr H

  have hSmall' : Module.finrank ℂ (L i)<Module.finrank ℂ E := by
    rw [hE,hDim]
    exact Nat.succ_lt_succ (hSmall i)
  have many := actual_strict_gram_angles_force_many_finite_neighbor_parameters
    L hCross hCount hWeight i hSmall' (k i) (hDim i) t hline (strict i)
  have hTwo (a : A) : ∃ c d : ℂ, ∀ v : K, C a v=(c • U v+d • V v:L i) := by
    refine ⟨e.repr a 1-s*e.repr a 2,e.repr a 2,fun v => ?_⟩
    have ha := e.sum_repr a
    rw [Fin.sum_univ_three] at ha
    have H := congrArg (fun y => C y v) ha
    have hv : C (e 0) v=0 := by rw [he]; exact v.2
    simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,hv,smul_zero,zero_add] at H
    change _=(e.repr a 1-s*e.repr a 2) • (U v:E)+(e.repr a 2) • (V v:E)
    rw [(hUV v).1,(hUV v).2,H.symm,map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply]
    module
  have normal (j : N) (v : L i) :
      ⟪normalCurve (fun r => w r) (star (t j)),v⟫_ℂ=0 ↔
        ∀ a b, b∈LinearMap.ker (C (x j.1)) → ⟪(v:E),C a b⟫_ℂ=0 := by
    let q : E := (normalCurve (fun r => w r) (star (t j)):L i)
    let R := projectedGramSubspace (L i) (L j.1)
    have hq0 : q≠0 := fun H => actual_normal_curve_nonzero (fun r => w r) w.linearIndependent _ (Subtype.ext H)
    have hq : q∈R := hCurve j
    have hR : R=Submodule.span ℂ {q} := by
      have hr : Submodule.span ℂ {q}≤R := (Submodule.span_singleton_le_iff_mem _ _).mpr hq
      symm
      apply Submodule.eq_of_le_of_finrank_eq hr
      have T : Module.finrank ℂ R≤1 := (actual_projected_gram_subspace_finrank_eq_range _ _).trans_le (hCross j.1 i (Ne.symm j.2.1))
      have L0 : Module.finrank ℂ (Submodule.span ℂ {q})=1 := finrank_span_singleton hq0
      rw [L0]
      exact le_antisymm (L0 ▸ Submodule.finrank_mono hr) T
    have hp (y : E) : ⟪(v:E),y⟫_ℂ=⟪(v:E),(L i).orthogonalProjectionFn y⟫_ℂ := by
      have H := (Submodule.mem_orthogonal _ _).mp (Submodule.sub_orthogonalProjection_mem_orthogonal y) (v:E) v.2
      simpa only [inner_sub_right,sub_eq_zero] using H
    have H : ⟪q,(v:E)⟫_ℂ=0 ↔ (v:E)∈(L j.1)ᗮ := by
      constructor
      · intro H
        apply (Submodule.mem_orthogonal _ _).mpr
        intro y hy
        have hproj : (L i).orthogonalProjectionFn y∈R := ⟨y,hy,rfl⟩
        obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp (hR ▸ hproj)
        have hz : ⟪(v:E),y⟫_ℂ=0 := by
          have hzq : ⟪(v:E),q⟫_ℂ=0 := by
            rw [←inner_conj_symm (𝕜:=ℂ),H]
            exact map_zero _
          rw [hp y,←hc,inner_smul_right,hzq,mul_zero]
        rw [←inner_conj_symm,hz,map_zero]
      · intro H
        obtain ⟨y,hy,heq⟩ := hq
        have hz := (Submodule.mem_orthogonal _ _).mp H y hy
        have hq' : (L i).orthogonalProjectionFn y=q := heq
        rw [←hq',←inner_conj_symm (𝕜:=ℂ),←hp y,←inner_conj_symm (𝕜:=ℂ),hz]
        simp only [map_zero]
    change ⟪q,(v:E)⟫_ℂ=0 ↔ _
    rw [H]
    constructor
    · intro Hv a b hb
      exact (Submodule.mem_orthogonal' _ _).mp Hv _ (Submodule.subset_span ⟨a,Submodule.mem_top,b,hb,rfl⟩)
    · intro Hv
      apply (Submodule.mem_orthogonal' _ _).mpr
      intro y hy
      refine Submodule.span_induction (p := fun y _ => ⟪(v:E),y⟫_ℂ=0) ?_ ?_ ?_ ?_ hy
      · rintro _ ⟨a,_,b,hb,rfl⟩; exact Hv a b hb
      · simp
      · intro y z _ _ hy hz; simp [inner_add_right,hy,hz]
      · intro c y _ hy; simp [inner_smul_right,hy]
  obtain ⟨α,β,hαβ⟩ := actual_local_pencil_correction_from_projected_crossed_gram
    C Cp g K (fun j : N => LinearMap.ker (C (x j.1))) (L i) D Dp mix (hD i)
    (fun j => hDp j.1) (k i) (hPos i) rfl U V hV hTwo w
    (fun s => by rw [hker]; exact Submodule.subset_span (Set.mem_singleton _)) t many normal
  refine ⟨α • e 1+β • (e 2+s • e 1),fun b hb => ?_⟩
  have H := hαβ (⟨b,hb⟩:K)
  change D b=α • (U (⟨b,hb⟩:K):E)+β • (V (⟨b,hb⟩:K):E) at H
  simpa only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,(hUV _).1,(hUV _).2] using H
#print axioms actual_old_fiber_has_added_gram_correction
end PPTRank
