import Suite.RankV10ActualNormalDirectionsAffineParameters
import Suite.RankV10ActualInjectiveBinaryPencilNormalCurve
import Suite.RankV10ActualNonzeroCrossProjectionNormalSlice
import Suite.RankV10ActualNeighborAngle
import Suite.RankV10ActualSharedAxisHyperplane
namespace PPTRank
open scoped InnerProductSpace Matrix BigOperators Classical
set_option maxHeartbeats 4700000

/-- The concrete source chart gives a genuine finite rational-normal
parameter family for all literal nonzero Gram neighbor projections,
compatible with the actual old first slice restrictions. -/
theorem actual_old_neighbor_binary_pencil_and_normal_curve
    {A B E E' J : Type*} [Fintype J]
    [AddCommGroup A] [Module ℂ A] [FiniteDimensional ℂ A]
    [AddCommGroup B] [Module ℂ B] [FiniteDimensional ℂ B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup E'] [InnerProductSpace ℂ E']
    (C : A →ₗ[ℂ] B →ₗ[ℂ] E) (Cp : A → B → E') (g : CrossGram (fun a b => C a b) Cp)
    (hA : Module.finrank ℂ A=3)
    (hE : Module.finrank ℂ E = Module.finrank ℂ B+1)
    (htwo : ∀ b : B, b≠0 → 2≤Module.finrank ℂ (LinearMap.range (C.flip b)))
    (x : J → A) (hx : ∀ i, x i≠0)
    (hx' : ∀ i j, i≠j → x j∉Submodule.span ℂ {x i})
    (hK : ∀ i, LinearMap.ker (C (x i))≠⊥)
    (i : J) :
    let K := LinearMap.ker (C (x i))
    let k := Module.finrank ℂ K
    let L (j : J) := gramSpan C ⊤ (LinearMap.ker (C (x j)))
    let N := {j : J // actualGramNeighbor L i j}
    ∃ (e : Basis (Fin 3) ℂ A) (s : ℂ) (u t : N → ℂ)
      (U V : K →ₗ[ℂ] L i)
      (w : Basis (Fin (k+1)) ℂ (L i)),
      e 0=x i ∧ (∀ j, u j≠0) ∧
      (∀ j, x j.1=(e.repr (x j.1) 0) • e 0 + u j • (e 1+t j • (e 2+s • e 1))) ∧
      (∀ b, (U b:E)=C (e 1) b ∧ (V b:E)=C (e 2+s • e 1) b) ∧
      (∀ t : ℂ, Function.Injective (U+t • V)) ∧ Function.Injective V ∧
      (∀ t : ℂ, (LinearMap.range (U+t • V))ᗮ=
        Submodule.span ℂ ({normalCurve (fun r => w r) (star t)}:Set (L i))) ∧
      (∀ j, ((normalCurve (fun r => w r) (star (t j)):L i):E) ∈ projectedGramSubspace (L i) (L j.1)) := by
  classical
  dsimp only
  let K := LinearMap.ker (C (x i))
  let k := Module.finrank ℂ K
  let L (j : J) := gramSpan C ⊤ (LinearMap.ker (C (x j)))
  let N := {j : J // actualGramNeighbor L i j}
  obtain ⟨e,he⟩ := actual_old_label_extends_to_first_basis_coordinate hA (x i) (hx i)
  obtain ⟨s,u,t,hu,ht⟩ := finite_old_normal_directions_have_shared_affine_parameter e
    (fun j : N => x j.1) (fun j => by rw [he]; exact hx' i j (j.2.1))
  let W := e 2+s • e 1
  let T (a : A) : K →ₗ[ℂ] L i := ((C a).comp K.subtype).codRestrict (L i)
    (fun b => Submodule.subset_span ⟨a,Submodule.mem_top,b,b.2,rfl⟩)
  let U := T (e 1)
  let V := T W
  have hNot (a : ℂ) : e 1+a • W∉Submodule.span ℂ {x i} := by
    intro H
    obtain ⟨r,hr⟩ := Submodule.mem_span_singleton.mp H
    rw [←he] at hr
    have h2 := congrArg (e.coord 2) hr
    have h1 := congrArg (e.coord 1) hr
    simp [W,Basis.coord_apply,Basis.repr_self,Finsupp.single_apply,smul_eq_mul] at h2 h1
    simp [←h2] at h1
  have hNot' : W∉Submodule.span ℂ {x i} := by
    intro H
    obtain ⟨r,hr⟩ := Submodule.mem_span_singleton.mp H
    rw [←he] at hr
    have h2 := congrArg (e.coord 2) hr
    simp [W,Basis.coord_apply,Basis.repr_self,Finsupp.single_apply,smul_eq_mul] at h2
  have hCC (b : K) (hb : b≠0) : LinearMap.ker (C.flip (b:B))=Submodule.span ℂ {x i} := by
    have hb0 : (b:B)≠0 := fun H => hb (Subtype.ext H)
    have hr := first_zero_fiber_at_most_line_in_dimension_three C hA htwo (b:B) hb0
    have hL : Submodule.span ℂ {x i}≤LinearMap.ker (C.flip (b:B)) :=
      (Submodule.span_singleton_le_iff_mem _ _).mpr b.2
    have H := finrank_span_singleton (K:=ℂ) (hx i)
    exact (Submodule.eq_of_le_of_finrank_eq hL
      (le_antisymm (Submodule.finrank_mono hL) (H.symm ▸ hr))).symm
  have hInject (a : A) (ha : a∉Submodule.span ℂ {x i}) : Function.Injective (T a) := by
    apply LinearMap.ker_eq_bot.mp
    rw [LinearMap.ker_eq_bot']
    intro b hb
    exact Classical.byContradiction fun h0 => ha ((hCC b h0) ▸
      (show a∈LinearMap.ker (C.flip (b:B)) from congrArg Subtype.val hb))
  have hFinite (a : ℂ) : Function.Injective (U+a • V) := by
    have H : U+a • V=T (e 1+a • W) := by
      apply LinearMap.ext
      intro b
      apply Subtype.ext
      change C (e 1) b+a • C W b=C (e 1+a • W) b
      simp [W,map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply]
    rw [H]
    exact hInject _ (hNot a)
  have hInfinity : Function.Injective V := hInject _ hNot'
  have hLi : Module.finrank ℂ (L i)=k+1 := by
    change Module.finrank ℂ (gramSpan C ⊤ (LinearMap.ker (C (x i)))) = Module.finrank ℂ (LinearMap.ker (C (x i)))+1
    rw [←he]
    exact three_by_n_zero_component_image_dimension C Cp g e hE htwo (he.symm ▸ hK i)
  let b := Module.finBasis ℂ K
  let f := (stdOrthonormalBasis ℂ (L i)).reindex (finCongr hLi)
  obtain ⟨w,hCurve⟩ := actual_injective_binary_pencil_normal_curve_basis b f U V hFinite hInfinity
  refine ⟨e,s,u,t,U,V,w,he,hu,ht,fun _ => ⟨rfl,rfl⟩,hFinite,hInfinity,hCurve,?_⟩
  intro j
  let R : Submodule ℂ (L i) := LinearMap.range ((L i).orthogonalProjection.toLinearMap.comp (L j.1).subtype)
  have hzR : R≠⊥ := by
    intro H
    have H' := LinearMap.range_eq_bot.mp H
    have HH : (L i).orthogonalProjection.comp (L j.1).subtypeL=0 := by
      apply ContinuousLinearMap.ext
      intro b
      exact DFunLike.congr_fun H' b
    obtain ⟨a,ha,b,hb,HN⟩ := (actual_gram_inner_incidence_iff_nonzero_cross_projection _ _).mp j.2.2
    have HB : (L i).orthogonalProjection b=0 := DFunLike.congr_fun HH (⟨b,hb⟩ : L j.1)
    exact HN ((Submodule.mem_orthogonal _ _).mp (Submodule.orthogonalProjection_eq_zero_iff.mp HB) a ha)
  have hMap : T (x j.1)=u j • (U+t j • V) := by
    apply LinearMap.ext
    intro b
    apply Subtype.ext
    change C (x j.1) b=u j • (C (e 1) b+t j • C W b)
    rw [ht j,map_add,map_smul,map_smul,map_add,map_smul,LinearMap.add_apply,
      LinearMap.smul_apply,LinearMap.smul_apply,LinearMap.add_apply,LinearMap.smul_apply]
    change (e.repr (x j.1) 0) • C (e 0) b+_=_
    rw [he,show C (x i) b=0 from b.2,smul_zero,zero_add]
  have hEq : R=(LinearMap.range (T (x j.1)))ᗮ := by
    have H := actual_nonzero_cross_projection_is_normal_to_slice C Cp g e hE htwo
      (he.symm ▸ hK i) (x j.1) (by rw [he]; exact hx' i j j.2.1)
    have HH := H (by
      change LinearMap.range
        ((gramSpan C ⊤ (LinearMap.ker (C (e 0)))).orthogonalProjection.toLinearMap.comp (L j.1).subtype)≠⊥
      rw [he]
      exact hzR)
    rw [he] at HH
    exact HH
  have hR' : normalCurve (fun r => w r) (star (t j))∈R := by
    rw [hEq,hMap,LinearMap.range_smul _ _ (hu j),hCurve]
    exact Submodule.subset_span (by simp)
  obtain ⟨v,hv⟩ := hR'
  exact ⟨v.1,v.2,congrArg Subtype.val hv⟩
#print axioms actual_old_neighbor_binary_pencil_and_normal_curve
end PPTRank

