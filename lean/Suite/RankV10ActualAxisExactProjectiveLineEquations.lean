import Suite.RankV10ActualSharedAxisHyperplane
import Suite.RankV10SaturatedAxisExactLines
import Suite.RankV10CommonAffineGraphCoordinateSystem
namespace PPTRank
open scoped InnerProductSpace BigOperators Classical
set_option maxHeartbeats 2800000
theorem codim_one_subspace_is_actual_functional_kernel
    {A : Type*} [AddCommGroup A] [Module ℂ A] [FiniteDimensional ℂ A]
    (P : Submodule ℂ A) (hP : Module.finrank ℂ P+1=Module.finrank ℂ A) :
    ∃ l : A →ₗ[ℂ] ℂ, l≠0 ∧ LinearMap.ker l=P := by
  have D := P.finrank_quotient_add_finrank
  have hq : Module.finrank ℂ (A ⧸ P)=Module.finrank ℂ ℂ := by rw [Module.finrank_self]; omega
  let E := LinearEquiv.ofFinrankEq (A ⧸ P) ℂ hq
  let l := E.toLinearMap.comp P.mkQ
  have hk : LinearMap.ker l=P := by
    rw [show l = E.toLinearMap.comp P.mkQ from rfl,LinearMap.ker_comp,
      LinearMap.ker_eq_bot.mpr E.injective,Submodule.comap_bot,Submodule.ker_mkQ]
  refine ⟨l,?_,hk⟩
  intro H
  rw [H,LinearMap.ker_zero] at hk
  rw [←hk,finrank_top] at hP
  omega

theorem positive_line_mass_with_small_weights_has_two_labels
    {I : Type*} [Fintype I] (p : I → Prop) [DecidablePred p]
    (k : I → ℕ) (n : ℕ) (hn : 0<n)
    (small : ∀ i, k i<n) (mass : (∑ i, if p i then k i else 0)=n) :
    ∃ i j, i≠j ∧ p i ∧ p j := by
  classical
  obtain ⟨i,hi⟩ : ∃ i,p i := by
    by_contra! H
    simp [H] at mass
    omega
  by_cases H : ∃ j, j≠i ∧ p j
  · obtain ⟨j,hj,hp⟩ := H
    exact ⟨i,j,Ne.symm hj,hi,hp⟩
  · rw [Finset.sum_eq_single i] at mass
    · rw [if_pos hi] at mass
      exact ((Nat.ne_of_lt (small i)) mass).elim
    · intro j _ hj
      exact if_neg (fun hp => H ⟨j,hj,hp⟩)
    · simp

/-- Actual projective labels of each axis occupy precisely one genuine
projective line. The line equations are produced, not supplied. -/
theorem actual_commuting_axis_obtains_exact_projective_line_equations
    {A E I F : Type*} [AddCommGroup A] [Module ℂ A] [FiniteDimensional ℂ A]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [Fintype I] (hA : Module.finrank ℂ A=3)
    (V : I → Submodule ℂ E) (x : I → A)
    (hPairIndependent : ∀ i j, i≠j → LinearIndependent ℂ (![x i,x j] : Fin 2 → A))
    (axis : F → E) (hAxis : ∀ e, axis e≠0)
    (n : ℕ) (hn : 0<n) (k : I → ℕ) (pos : ∀ i, 0<k i) (small : ∀ i, k i<n)
    (mass : ∀ e, (∑ i, if axis e∈V i then k i else 0)=n)
    (lineMass : ∀ P : Submodule ℂ A, Module.finrank ℂ P=2 →
      (∑ i, if x i ∈ P then k i else 0)≤n)
    (pairUnique : ∀ e f, e≠f → ∀ i j, axis e∈V i → axis f∈V i →
      axis e∈V j → axis f∈V j → i=j)
    (rankOne : ∀ (e : F) i j, i≠j → axis e∈V i → axis e∈V j →
      Module.finrank ℂ (projectedGramSubspace (V i) (V j))=1)
    (direction : ∀ k l m, k≠l → k≠m →
      projectedGramSubspace (V k) (V l)=projectedGramSubspace (V k) (V m) →
      x m∈Submodule.span ℂ ({x k,x l}:Set A)) :
    ∃ l : F → A →ₗ[ℂ] ℂ, (∀ e, l e≠0) ∧
      Function.Injective (fun e => LinearMap.ker (l e)) ∧
      (∀ e i, l e (x i)=0 ↔ axis e∈V i) ∧
      (∀ e, ∃ i j, i≠j ∧ axis e∈V i ∧ axis e∈V j) := by
  classical
  let T := {P : Submodule ℂ A // Module.finrank ℂ P=2}
  let occ (e : F) (i : I) := axis e∈V i
  let on (P : T) (i : I) := x i∈P.1
  have hOn (e : F) : ∃ P : T, ∀ i, occ e i → on P i := by
    obtain ⟨i,j,hd,hi,hj⟩ := positive_line_mass_with_small_weights_has_two_labels
      (occ e) k n hn small (mass e)
    let P := Submodule.span ℂ ({x i,x j}:Set A)
    have he : Set.range (![x i,x j] : Fin 2 → A) = {x i,x j} := by
      ext z
      simp only [Set.mem_range,Set.mem_insert_iff,Set.mem_singleton_iff]
      constructor
      · rintro ⟨r,rfl⟩
        fin_cases r <;> simp
      · rintro (rfl|rfl)
        · exact ⟨0,rfl⟩
        · exact ⟨1,rfl⟩
    have hDim := finrank_span_eq_card (hPairIndependent i j hd)
    rw [he,Fintype.card_fin] at hDim
    exact ⟨⟨P,hDim⟩,fun s hs => common_gram_axis_label_vectors_are_collinear
      V x (axis e) (hAxis e) i j hd hi hj (rankOne e) direction s hs⟩
  obtain ⟨P,hExact,hTwo⟩ := saturated_commuting_axes_have_distinct_exact_lines occ on k n
    pos small hn mass (fun j => lineMass j.1 j.2) hOn pairUnique
  choose l hl hk using fun e => codim_one_subspace_is_actual_functional_kernel (P e).1
    (by rw [(P e).2,hA])
  refine ⟨l,hl,fun e f H => P.injective (Subtype.ext ?_),?_,hTwo⟩
  · change LinearMap.ker (l e)=LinearMap.ker (l f) at H
    simpa only [hk] using H
  · intro e i
    rw [←LinearMap.mem_ker,hk]
    exact hExact e i
#print axioms codim_one_subspace_is_actual_functional_kernel
#print axioms positive_line_mass_with_small_weights_has_two_labels
#print axioms actual_commuting_axis_obtains_exact_projective_line_equations
end PPTRank
