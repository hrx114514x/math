import Suite.RankV10Simultaneous
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

open scoped Polynomial
namespace PPTRank
set_option maxHeartbeats 1400000

/-- Finite proper complex linear subspaces admit a simultaneously
avoiding point, by actual separating duals and real-line polynomials. -/
theorem outside_finitely_many_proper_subspaces
    {H I : Type*} [AddCommGroup H] [Module ℂ H] [Fintype I]
    (W : I → Submodule ℂ H) (hproper : ∀ i, W i < ⊤) :
    ∃ u : H, ∀ i, u ∉ W i := by
  classical
  letI : Module ℝ H := Module.compHom H (algebraMap ℝ ℂ)
  have hex (i : I) : ∃ (f : H →ₗ[ℂ] ℂ) (u : H), f u = 1 ∧ (W i).map f = ⊥ := by
    obtain ⟨f,hf,hW⟩ := Submodule.exists_dual_map_eq_bot_of_lt_top (hproper i) inferInstance
    obtain ⟨u,hu⟩ : ∃ u, f u ≠ 0 := by
      apply Classical.byContradiction
      intro hall
      apply hf
      ext x
      exact not_ne_iff.mp (fun hx => hall ⟨x,hx⟩)
    refine ⟨f,(f u)⁻¹ • u,?_ ,hW⟩
    rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hu]
  choose f u hfu hmap using hex
  let q (i : I) (w : H) := (f i w).re
  have hl (i : I) (x y : H) : ∃ P : ℝ[X], ∀ t : ℝ,
      P.eval t = q i (x + t • (y - x)) := by
    refine ⟨Polynomial.C (q i x) + Polynomial.X * Polynomial.C (q i (y-x)), fun t => ?_⟩
    rw [show t • (y - x) = (t:ℂ) • (y - x) by rfl]
    simp [q, Complex.add_re, Complex.mul_re]
  have hn (i : I) : ∃ x, q i x ≠ 0 := ⟨u i, by simp [q,hfu]⟩
  obtain ⟨x,hx⟩ := exists_all_nonzero_of_line_polynomials q hl hn Finset.univ
  refine ⟨x,fun i hxW => hx i (Finset.mem_univ i) ?_⟩
  have hm : f i x ∈ (W i).map (f i) := ⟨x,hxW,rfl⟩
  have hz : f i x = 0 := by simpa only [hmap, Submodule.mem_bot] using hm
  simp [q,hz]

/-- Two explicitly chosen directions span a plane meeting any of the
finitely many codimension-at-least-two subspaces only at zero.
This is a geometric input for avoiding all maximal-minor rank drops
on a projective line, not yet a rank-drop classification for a matrix. -/
theorem exists_plane_transverse_to_finite_codim_two
    {H I : Type*} [AddCommGroup H] [Module ℂ H] [FiniteDimensional ℂ H]
    [Fintype I] [Nonempty I] (W : I → Submodule ℂ H)
    (hcodim : ∀ i, Module.finrank ℂ (W i) + 2 ≤ Module.finrank ℂ H) :
    ∃ u v : H, ∀ i (a b : ℂ), a • u + b • v ∈ W i → a = 0 ∧ b = 0 := by
  classical
  have hproper (i : I) : W i < ⊤ := by
    rw [lt_top_iff_ne_top]
    intro he
    have hi := hcodim i
    rw [he, finrank_top] at hi
    omega
  obtain ⟨u,hu⟩ := outside_finitely_many_proper_subspaces W hproper
  have hu0 : u ≠ 0 := fun he => hu (Classical.choice ‹Nonempty I›) (he ▸ (W _).zero_mem)
  let L : Submodule ℂ H := Submodule.span ℂ {u}
  let W' (i : I) := W i ⊔ L
  have hdL : Module.finrank ℂ L = 1 := finrank_span_singleton hu0
  have hproper' (i : I) : W' i < ⊤ := by
    rw [lt_top_iff_ne_top]
    intro he
    have hi := hcodim i
    have hsum := Submodule.finrank_add_le_finrank_add_finrank (W i) L
    change Module.finrank ℂ (W' i) ≤ _ at hsum
    rw [he, finrank_top, hdL] at hsum
    omega
  obtain ⟨v,hv⟩ := outside_finitely_many_proper_subspaces W' hproper'
  refine ⟨u,v,fun i a b h => ?_⟩
  have hax : a • u ∈ W' i :=
    Submodule.mem_sup_right (L.smul_mem a (Submodule.mem_span_singleton_self u))
  have hb : b = 0 := by
    apply Classical.byContradiction
    intro hb
    have hmem := (W' i).sub_mem (Submodule.mem_sup_left h : a • u + b • v ∈ W' i) hax
    have hmem' : b • v ∈ W' i := by simpa using hmem
    exact hv i (by simpa [smul_smul,inv_mul_cancel₀ hb] using (W' i).smul_mem b⁻¹ hmem')
  refine ⟨?_,hb⟩
  have ha : a • u ∈ W i := by simpa [hb] using h
  apply Classical.byContradiction
  intro ha'
  exact hu i (by simpa [smul_smul,inv_mul_cancel₀ ha'] using (W i).smul_mem a⁻¹ ha)

#print axioms outside_finitely_many_proper_subspaces
#print axioms exists_plane_transverse_to_finite_codim_two
end PPTRank
