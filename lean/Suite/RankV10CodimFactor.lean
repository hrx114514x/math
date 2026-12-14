import Suite.RankV10TransversePlane
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Analysis.Complex.Polynomial.Basic

open scoped Polynomial
namespace PPTRank
open Polynomial
set_option maxHeartbeats 1600000

noncomputable def restrictionToAffineLine {σ : Type*} (v u : σ → ℂ) :
    MvPolynomial σ ℂ →+* ℂ[X] :=
  MvPolynomial.eval₂Hom Polynomial.C (fun i => Polynomial.C (v i) + X * Polynomial.C (u i))

theorem eval_restrictionToAffineLine {σ : Type*} (P : MvPolynomial σ ℂ)
    (v u : σ → ℂ) (t : ℂ) :
    (restrictionToAffineLine v u P).eval t = MvPolynomial.eval (v + t • u) P := by
  have h : (Polynomial.evalRingHom t).comp (restrictionToAffineLine v u) =
      MvPolynomial.eval (v + t • u) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [restrictionToAffineLine, RingHom.comp_apply]
    · intro i
      simp [restrictionToAffineLine, RingHom.comp_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      exact mul_comm _ _
  exact RingHom.congr_fun h P

/-- If the common zero set of finitely or infinitely many complex
polynomials is contained in a finite union of linear subspaces of
codimension at least two, they have no common nonunit factor. The proof
uses a translated affine line avoiding the entire union, on which an
alleged factor has two distinct values and hence a root. -/
theorem no_common_irreducible_factor_of_codim_two_union
    {σ I J : Type*} [Fintype σ] [Fintype I] (W : I → Submodule ℂ (σ → ℂ))
    (codim : ∀ i, Module.finrank ℂ (W i) + 2 ≤ Module.finrank ℂ (σ → ℂ))
    (F : J → MvPolynomial σ ℂ)
    (zeros : ∀ x : σ → ℂ, (∀ j, MvPolynomial.eval x (F j) = 0) → ∃ i, x ∈ W i)
    (P : MvPolynomial σ ℂ) (hirr : Irreducible P) :
    ∃ j, ¬ P ∣ F j := by
  classical
  apply Classical.byContradiction
  intro hall
  have hdvd (j : J) : P ∣ F j := Classical.byContradiction fun h => hall ⟨j,h⟩
  obtain ⟨u,hu⟩ : ∃ u : σ → ℂ, MvPolynomial.eval u P ≠ MvPolynomial.eval 0 P := by
    apply Classical.byContradiction
    intro h
    have he : P = MvPolynomial.C (MvPolynomial.eval 0 P) := by
      apply MvPolynomial.funext
      intro x
      simpa using not_ne_iff.mp (fun hx => h ⟨x,hx⟩)
    have hz : MvPolynomial.eval 0 P ≠ 0 := by
      intro h0
      apply hirr.ne_zero
      rw [he,h0,map_zero]
    exact hirr.not_isUnit (he ▸ (isUnit_iff_ne_zero.mpr hz).map MvPolynomial.C)
  let L : Submodule ℂ (σ → ℂ) := Submodule.span ℂ {u}
  have hL : Module.finrank ℂ L ≤ 1 := by
    by_cases h : u = 0
    · change Module.finrank ℂ (Submodule.span ℂ {u}) ≤ 1
      rw [h, Submodule.span_zero_singleton, finrank_bot]
      decide
    · exact (finrank_span_singleton h).le
  let W' (i : I) := W i ⊔ L
  have hproper (i : I) : W' i < ⊤ := by
    rw [lt_top_iff_ne_top]
    intro he
    have hsum := Submodule.finrank_add_le_finrank_add_finrank (W i) L
    change Module.finrank ℂ (W' i) ≤ _ at hsum
    rw [he,finrank_top] at hsum
    have hi := codim i
    omega
  obtain ⟨w,hw⟩ := outside_finitely_many_proper_subspaces W' hproper
  let D := restrictionToAffineLine u w P - restrictionToAffineLine (0 : σ → ℂ) w P
  have hD : D ≠ 0 := by
    intro he
    have hd : D.eval 0 = MvPolynomial.eval u P - MvPolynomial.eval 0 P := by
      simp [D, eval_restrictionToAffineLine]
    exact hu (sub_eq_zero.mp (hd.symm.trans (by simp [he])))
  have hXD : X * D ≠ 0 := mul_ne_zero X_ne_zero hD
  obtain ⟨t,ht⟩ : ∃ t : ℂ, (X * D).eval t ≠ 0 := by
    apply Classical.byContradiction
    intro hh
    apply hXD
    apply Polynomial.zero_of_eval_zero
    intro z
    exact not_ne_iff.mp (fun hz => hh ⟨z,hz⟩)
  simp only [eval_mul, eval_X, mul_ne_zero_iff] at ht
  let v := t • w
  have hg : MvPolynomial.eval (v + u) P ≠ MvPolynomial.eval v P := by
    have htD := ht.2
    change (restrictionToAffineLine u w P - restrictionToAffineLine 0 w P).eval t ≠ 0 at htD
    simp only [eval_sub, eval_restrictionToAffineLine, zero_add, sub_ne_zero] at htD
    simpa [v, add_comm] using htD
  let Q := restrictionToAffineLine v u P
  have hQ : Q.degree ≠ 0 := by
    intro hd
    have hnat : Q.natDegree = 0 := natDegree_eq_of_degree_eq_some hd
    have hq := Polynomial.eq_C_of_natDegree_le_zero hnat.le
    apply hg
    calc
      MvPolynomial.eval (v+u) P = Q.eval 1 := by simp [Q, eval_restrictionToAffineLine]
      _ = Q.eval 0 := by rw [hq]; simp
      _ = MvPolynomial.eval v P := by simp [Q, eval_restrictionToAffineLine]
  obtain ⟨s,hs⟩ := IsAlgClosed.exists_root Q hQ
  have hz : MvPolynomial.eval (v + s • u) P = 0 :=
    (eval_restrictionToAffineLine P v u s).symm.trans hs
  have allzero (j : J) : MvPolynomial.eval (v + s • u) (F j) = 0 := by
    obtain ⟨q,hq⟩ := hdvd j
    rw [hq,map_mul,hz,zero_mul]
  obtain ⟨i,hi⟩ := zeros (v + s • u) allzero
  have hsU : s • u ∈ W' i :=
    Submodule.mem_sup_right (L.smul_mem s (Submodule.mem_span_singleton_self u))
  have hvU : v ∈ W' i := by
    simpa using (W' i).sub_mem (Submodule.mem_sup_left hi : v + s • u ∈ W' i) hsU
  exact hw i (by simpa [v,smul_smul,inv_mul_cancel₀ ht.1] using (W' i).smul_mem t⁻¹ hvU)

#print axioms eval_restrictionToAffineLine
#print axioms no_common_irreducible_factor_of_codim_two_union
end PPTRank
