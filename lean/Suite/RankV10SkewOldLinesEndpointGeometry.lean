import Suite.RankLineConcurrency
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
namespace PPTRank
open scoped BigOperators
set_option maxHeartbeats 2300000
/-- If the affine lines u+Cx and v+Cy are skew and x,y independent,
their two directions and the displacement form an independent frame. -/
theorem skew_old_lines_give_independent_endpoint_frame
    {A : Type*} [AddCommGroup A] [Module ℂ A] (u v x y : A)
    (hDir : LinearIndependent ℂ (![x,y] : Fin 2 → A))
    (skew : ∀ a b : ℂ, u+a • x≠v+b • y) :
    LinearIndependent ℂ (![x,y,v-u] : Fin 3 → A) := by
  apply Fintype.linearIndependent_iff.mpr
  intro c H
  rw [Fin.sum_univ_three] at H
  change c 0 • x+c 1 • y+c 2 • (v-u)=0 at H
  have h2 : c 2=0 := by
    by_cases h : c 2=0
    · exact h
    exfalso
    apply skew (-(c 0/c 2)) (c 1/c 2)
    have G := congrArg (fun q : A => (c 2)⁻¹ • q) H
    simp only [smul_add,smul_smul,inv_mul_cancel₀ h,one_smul,smul_zero] at G
    have G₁ : (c 2)⁻¹*c 0=c 0/c 2 := by ring
    have G₂ : (c 2)⁻¹*c 1=c 1/c 2 := by ring
    rw [G₁,G₂] at G
    rw [neg_smul]
    apply sub_eq_zero.mp
    calc
      u + -((c 0/c 2) • x) - (v+(c 1/c 2) • y) =
        -((c 0/c 2) • x+(c 1/c 2) • y+(v-u)) := by abel
      _ = 0 := by rw [G,neg_zero]
  have G : c 0 • x+c 1 • y=0 := by simpa [h2] using H
  have he := (LinearIndependent.pair_iff.mp hDir) _ _ G
  intro i
  fin_cases i
  · exact he.1
  · exact he.2
  · exact h2

/-- Two connector lines meeting both skew old lines can intersect only
if their endpoint on one of the old lines is the same. -/
theorem skew_connector_lines_intersect_only_at_shared_endpoint
    {A : Type*} [AddCommGroup A] [Module ℂ A] (u v x y : A)
    (hFrame : LinearIndependent ℂ (![x,y,v-u] : Fin 3 → A))
    (p q p' q' s t : ℂ)
    (meet : (u+p • x)+s • ((v+q • y)-(u+p • x)) =
      (u+p' • x)+t • ((v+q' • y)-(u+p' • x))) :
    p=p' ∨ q=q' := by
  have H : ((1-s)*p-(1-t)*p') • x + (s*q-t*q') • y + (s-t) • (v-u)=0 := by
    have H := sub_eq_zero.mpr meet
    simp only [sub_mul,one_mul,sub_smul,smul_add,smul_sub,smul_smul,one_smul] at H ⊢
    abel_nf at H ⊢
    exact H
  have he := Fintype.linearIndependent_iff.mp hFrame
    (![(1-s)*p-(1-t)*p',s*q-t*q',s-t] : Fin 3 → ℂ)
    (by rw [Fin.sum_univ_three]; exact H)
  have hst : s=t := sub_eq_zero.mp (he 2)
  subst t
  by_cases hs : s=0
  · left
    have G := he 0
    simpa [hs,sub_eq_zero] using G
  · right
    exact mul_left_cancel₀ hs (sub_eq_zero.mp (he 1))
#print axioms skew_old_lines_give_independent_endpoint_frame
#print axioms skew_connector_lines_intersect_only_at_shared_endpoint
/-- Every connector direction escapes the span of the two skew
directions, and equal end points force the appropriate projective
collinearity of the other old direction and the two connectors. -/
theorem skew_connector_directions_and_endpoint_collinearity
    {A : Type*} [AddCommGroup A] [Module ℂ A] (u v x y : A)
    (hFrame : LinearIndependent ℂ (![x,y,v-u] : Fin 3 → A))
    (p q p' q' : ℂ) :
    let d := (v+q • y)-(u+p • x)
    let d' := (v+q' • y)-(u+p' • x)
    d∉Submodule.span ℂ ({x,y}:Set A) ∧
      (p=p' → d'∈Submodule.span ℂ ({y,d}:Set A)) ∧
      (q=q' → d'∈Submodule.span ℂ ({x,d}:Set A)) := by
  classical
  dsimp only
  refine ⟨?_,?_,?_⟩
  · intro H
    have H' : ∃ a b : ℂ, a • x+b • y=(v+q • y)-(u+p • x) := by
      rwa [Submodule.mem_span_pair] at H
    obtain ⟨a,b,H''⟩ := H'
    have hz : (p+a) • x+(b-q) • y+(-1:ℂ) • (v-u)=0 := by
      simp only [add_smul,sub_smul,neg_smul,one_smul]
      have Z := sub_eq_zero.mpr H''
      abel_nf at Z ⊢
      exact Z
    have G := Fintype.linearIndependent_iff.mp hFrame
      (![p+a,b-q,-1] : Fin 3 → ℂ) (by rw [Fin.sum_univ_three]; exact hz)
    exact neg_ne_zero.mpr one_ne_zero (G 2)
  · intro h
    subst p'
    have G : (v+q' • y)-(u+p • x) =
        (q'-q) • y+((v+q • y)-(u+p • x)) := by rw [sub_smul]; abel
    rw [G]
    apply Submodule.add_mem
    · exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
    · exact Submodule.subset_span (by simp)
  · intro h
    subst q'
    have G : (v+q • y)-(u+p' • x) =
        (p-p') • x+((v+q • y)-(u+p • x)) := by rw [sub_smul]; abel
    rw [G]
    apply Submodule.add_mem
    · exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
    · exact Submodule.subset_span (by simp)
#print axioms skew_connector_directions_and_endpoint_collinearity
end PPTRank
