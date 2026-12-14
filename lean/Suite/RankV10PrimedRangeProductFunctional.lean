import Suite.RankV10AbstractGramCone
namespace PPTRank
open scoped Matrix InnerProductSpace BigOperators Classical
set_option maxHeartbeats 3900000
/-- A literal product column in a primed Gram range gives a nonzero
output vector whose pairing is a rank-one product functional, with
the conjugation forced by the actual semilinear first factor. -/
theorem primed_actual_gram_range_product_gives_product_functional
    {A B E I J : Type*} [Fintype I] [Fintype J]
    [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (Cp : A→ₛₗ[starRingEnd ℂ] B→ₗ[ℂ] E)
    (d : Basis I ℂ A) (e : Basis J ℂ B) (a : I→ℂ) (b : J→ℂ)
    (hn : (fun p : I×J => a p.1*b p.2)≠0)
    (hr : (fun p : I×J => a p.1*b p.2) ∈ LinearMap.range
      (actualGramMatrix (fun p : I×J => Cp (d p.1) (e p.2))).mulVecLin) :
    ∃ (u : E) (l : A→ₗ[ℂ] ℂ) (r : B→ₗ[ℂ] ℂ), u≠0 ∧ l≠0 ∧ r≠0 ∧
      ∀ x y, ⟪u,Cp x y⟫_ℂ=star (l x)*r y := by
  classical
  obtain ⟨z,hz⟩ := hr
  let f (p : I×J) := Cp (d p.1) (e p.2)
  let u := ∑ p,z p • f p
  let l := d.constr ℂ a
  let r := e.constr ℂ (fun j => star (b j))
  have hA : ∃ p : I×J, a p.1*b p.2≠0 := by
    by_contra! H
    exact hn (funext H)
  obtain ⟨p,hp⟩ := hA
  have hl (i : I) : l (d i)=a i := by simp [l]
  have hr (j : J) : r (e j)=star (b j) := by simp [r]
  have hgrid (i : I) (j : J) : ⟪Cp (d i) (e j),u⟫_ℂ=a i*b j := by
    have H := congrFun hz (i,j)
    change (∑ q,⟪f (i,j),f q⟫_ℂ*z q)=a i*b j at H
    change ⟪f (i,j),∑ q,z q • f q⟫_ℂ=_
    simpa only [inner_sum,inner_smul_right,mul_comm] using H
  have hgu (i : I) (j : J) : ⟪u,Cp (d i) (e j)⟫_ℂ=star (l (d i))*r (e j) := by
    rw [←inner_conj_symm (𝕜:=ℂ),hgrid,hl,hr]
    simp [star_mul,mul_comm]
  have hl0 : l≠0 := by
    intro H
    have hh := hl p.1
    rw [H,LinearMap.zero_apply] at hh
    exact hp (by rw [←hh,zero_mul])
  have hr0 : r≠0 := by
    intro H
    have hh := hr p.2
    rw [H,LinearMap.zero_apply] at hh
    have v := congrArg star hh
    rw [star_zero,star_star] at v
    exact hp (by rw [←v,mul_zero])
  have hu0 : u≠0 := fun H => hp (by have h := hgrid p.1 p.2; rw [H,inner_zero_right] at h; exact h.symm)
  refine ⟨u,l,r,hu0,hl0,hr0,fun x y => ?_⟩
  let Iu := (innerSL ℂ u).toLinearMap
  have hFirst (i : I) (y : B) : ⟪u,Cp (d i) y⟫_ℂ=star (l (d i))*r y := by
    have H : Iu.comp (Cp (d i))=star (l (d i)) • r := e.ext fun j => hgu i j
    exact congrArg (fun F : B→ₗ[ℂ] ℂ => F y) H
  let proj : A→ₛₗ[starRingEnd ℂ] ℂ := Iu.comp (Cp.flip y)
  let f : A→ₛₗ[starRingEnd ℂ] ℂ := {
    toFun := fun x => star (l x)*r y
    map_add' := fun x z => by simp [star_add,add_mul]
    map_smul' := fun c x => by simp [smul_eq_mul,star_mul]; ring }
  have H : proj=f := d.ext fun i => hFirst i y
  exact congrArg (fun F : A→ₛₗ[starRingEnd ℂ] ℂ => F x) H
#print axioms primed_actual_gram_range_product_gives_product_functional
end PPTRank
