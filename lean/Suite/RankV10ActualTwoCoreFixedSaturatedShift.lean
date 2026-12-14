import Suite.RankV10ActualOldInnerTwoWholeProjection
import Suite.RankV10SaturatedGoodSliceInnerNonnegative
import Suite.RankV10EveryGoodSliceResidualCancel
import Suite.RankV10ActualGramCommonShift

namespace PPTRank
open scoped Matrix InnerProductSpace ComplexOrder BigOperators
set_option maxHeartbeats 5600000

/-- The genuine t=2 old inner comparison now supplies all zero-difference
inputs for the generic-slice residual cancellation. The original
inner second space is shifted by one fixed linear map into the old
zero fiber, and both original Gram families land in their actual
inner spans for all first parameters. -/
theorem actual_two_core_has_fixed_inner_shift_from_true_saturation
    {A B E E' σ n m ι κ : Type 0}
    [Fintype σ] [Fintype n] [Fintype m] [Fintype ι]
    [NormedAddCommGroup A] [NormedSpace ℂ A] [FiniteDimensional ℂ A]
    [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup E'] [InnerProductSpace ℂ E'] [FiniteDimensional ℂ E']
    (C : A→ₗ[ℂ] B→ₗ[ℂ] E) (Cp : A→B→ₗ[ℂ] E')
    (g : CrossGram (fun a b=>C a b) (fun a b=>Cp a b))
    (U H : Submodule ℂ A) (comp : IsCompl U H)
    (htwo : ∀ b : B,b≠0→2≤Module.finrank ℂ (LinearMap.range (C.flip b)))
    (e : Basis σ ℂ H) (bv : Basis n ℂ (zeroFiber C U)) (be : Basis m ℂ E)
    (Q : Submodule ℂ B)
    (dimIn : Module.finrank ℂ (LinearMap.range ((LinearMap.domRestrict' Q).comp (C.comp U.subtype)))=2)
    (rankIn : Module.finrank ℂ (gramSpan C U Q)=Module.finrank ℂ Q+1)
    (fullIn : ∀ q : Q,(∀ u : U,C u q=0)→q=0)
    (d : ℕ) (dimE : Module.finrank ℂ E=Module.finrank ℂ B+d)
    (sat : Fintype.card ι+surplus C U=d)
    (f : κ→(σ→ℂ)→ℝ) (G : Finset κ) (y : σ→ℂ) (hy : ∀ i∈G,f i y≠0)
    (line : ∀ i (x : σ→ℂ),∃ p : Polynomial ℝ,∀ t : ℝ,p.eval t =
      f i (fun s=>x s+(t:ℂ)*(y s-x s)))
    (inj : ∀ z,(∀ i∈G,f i z≠0)→Function.Injective
      (fun s : zeroFiber C U=>C (e.equivFun.symm z) s)) :
    let S := gramSpan C U ⊤
    let Sp := primedOldSpan (fun a b=>Cp a b) U
    let R := gramSpan C U Q
    let Rp := actualOldInnerPrimedSpan Cp U Q
    (∀ (h : H) (q : Q),S.orthogonalProjectionFn (C h q)∈R ∧
      Sp.orthogonalProjectionFn (Cp h q)∈Rp) →
    (∀ z,(∀ i∈G,f i z≠0) →
      let h := e.equivFun.symm z
      let D := S.orthogonalProjection.toLinearMap.comp (C h)
      let Dp := Sp.orthogonalProjection.toLinearMap.comp (Cp h)
      ∃ w : ι→B,
        (∀ i,‖D (w i)‖^2-‖Dp (w i)‖^2<0) ∧
        (∀ i j,i≠j→⟪D (w i),D (w j)⟫_ℂ=0 ∧ ⟪Dp (w i),Dp (w j)⟫_ℂ=0) ∧
        (∀ (q : Q) i,⟪D (w i),D q⟫_ℂ=0 ∧ ⟪Dp (w i),Dp q⟫_ℂ=0)) →
    ∃ shift : Q→ₗ[ℂ] zeroFiber C U,
      Function.Injective (Q.subtype-(zeroFiber C U).subtype.comp shift) ∧
      ∀ (a : A) (q : Q), C a ((q:B)-(shift q:B))∈R ∧ Cp a ((q:B)-(shift q:B))∈Rp := by
  classical
  intro S Sp R Rp projIn extGeom
  have dis (q : Q) (hq : (q:B)∈zeroFiber C U) : q=0 :=
    fullIn q (fun a=>mem_zeroFiber.mp hq a a.property)
  have hAll := actual_generic_two_sided_inner_shifts_become_fixed_linear
    C Cp g U H comp htwo e bv be Q.subtype dis f G y hy line inj
  have solve : ∀ z,(∀ i∈G,f i z≠0) → ∀ t : Q,∃ s : zeroFiber C U,
      ((LinearMap.id-S.subtype.comp S.orthogonalProjection.toLinearMap) : E→ₗ[ℂ] E)
        (C (e.equivFun.symm z) ((t:B)-(s:B)))=0 ∧
      ((LinearMap.id-Sp.subtype.comp Sp.orthogonalProjection.toLinearMap) : E'→ₗ[ℂ] E')
        (Cp (e.equivFun.symm z) ((t:B)-(s:B)))=0 := by
    intro z hz t
    let h := e.equivFun.symm z
    obtain ⟨w,neg,orth,innerOrth⟩ := extGeom z hz
    have hpos (q : Q) : 0≤‖S.orthogonalProjection (C h q)‖^2-
        ‖Sp.orthogonalProjection (Cp h q)‖^2 :=
      actual_saturated_nonnegative_inner_form_at_every_good_slice C Cp g U d dimE h (inj z hz) w sat q
        neg orth (innerOrth q)
    have hZero := actual_old_inner_two_forces_whole_projection_norm_eq C Cp g U Q h dimIn rankIn fullIn
      (fun q=>(projIn h q).1) (fun q=>(projIn h q).2) hpos
    obtain ⟨shift,hs⟩ := actual_saturated_zero_inner_difference_kills_both_shifted_residuals C Cp g U d dimE
      h (inj z hz) w sat neg orth
    obtain ⟨hu,hp⟩ := hs t (sub_eq_zero.mpr (hZero t)) (innerOrth t)
    refine ⟨shift t,?_,?_⟩
    · let v := C h ((t:B)-(shift t:B))
      have hv := S.orthogonalProjection_add_orthogonalProjection_orthogonal v
      change Sᗮ.orthogonalProjection v=0 at hu
      rw [hu,Submodule.coe_zero,add_zero] at hv
      change v - (S.orthogonalProjection v:E)=0
      rw [hv,sub_self]
    · let v := Cp h ((t:B)-(shift t:B))
      have hv := Sp.orthogonalProjection_add_orthogonalProjection_orthogonal v
      change Spᗮ.orthogonalProjection v=0 at hp
      rw [hp,Submodule.coe_zero,add_zero] at hv
      change v - (Sp.orthogonalProjection v:E')=0
      rw [hv,sub_self]
  obtain ⟨shift,hsInj,hs⟩ := hAll solve
  refine ⟨shift,hsInj,?_⟩
  intro a q
  obtain ⟨u,h,ha,_⟩ := Submodule.existsUnique_add_of_isCompl comp a
  change (u:A)+(h:A)=a at ha
  have hu : C u (shift q:B)=0 := mem_zeroFiber.mp (shift q).property u u.property
  have hup : Cp u (shift q:B)=0 := (paired_zeros g (u:A) (shift q:B)).mp hu
  have innerC : C u q ∈ R := Submodule.subset_span ⟨u,u.property,q,q.property,rfl⟩
  have innerCp : Cp u q ∈ Rp := Submodule.subset_span ⟨u,u.property,q,q.property,rfl⟩
  have hv : S.orthogonalProjection (C h (shift q:B))=0 :=
    Submodule.orthogonalProjection_eq_zero_iff.mpr (unused_second_image_orthogonal C _ g U h (shift q).property)
  have hvp : Sp.orthogonalProjection (Cp h (shift q:B))=0 :=
    Submodule.orthogonalProjection_eq_zero_iff.mpr (primed_unused_second_image_orthogonal C _ g U h (shift q).property)
  obtain ⟨h₁,h₂⟩ := hs h q
  change C h ((q:B)-(shift q:B)) -
    (S.orthogonalProjection (C h ((q:B)-(shift q:B))):E)=0 at h₁
  change Cp h ((q:B)-(shift q:B)) -
    (Sp.orthogonalProjection (Cp h ((q:B)-(shift q:B))):E')=0 at h₂
  have hh : C h ((q:B)-(shift q:B)) = S.orthogonalProjectionFn (C h q) := by
    rw [map_sub (C h),map_sub,hv,sub_zero] at h₁
    exact sub_eq_zero.mp (by simpa [map_sub,Submodule.orthogonalProjectionFn] using h₁)
  have hhp : Cp h ((q:B)-(shift q:B)) = Sp.orthogonalProjectionFn (Cp h q) := by
    rw [map_sub (Cp h),map_sub,hvp,sub_zero] at h₂
    exact sub_eq_zero.mp (by simpa [map_sub,Submodule.orthogonalProjectionFn] using h₂)
  obtain ⟨psub,_⟩ := primed_sub_and_conj_smul_of_crossgram C (fun a b=>Cp a b) g
  have padd (x z : A) (t : B) : Cp (x+z) t=Cp x t+Cp z t := by
    have H := psub (x+z) z t
    change Cp (x+z-z) t=Cp (x+z) t-Cp z t at H
    rw [add_sub_cancel_right] at H
    exact (eq_sub_iff_add_eq.mp H).symm
  rw [←ha,map_add,LinearMap.add_apply,padd,hh,hhp,map_sub (C u),map_sub (Cp u),hu,hup,sub_zero,sub_zero]
  exact ⟨R.add_mem innerC (projIn h q).1,Rp.add_mem innerCp (projIn h q).2⟩

end PPTRank

#print axioms PPTRank.actual_two_core_has_fixed_inner_shift_from_true_saturation
