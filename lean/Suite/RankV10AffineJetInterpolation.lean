import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Data.Complex.Basic

namespace PPTRank
set_option maxHeartbeats 1300000

/-- The actual affine point ideal. Its powers cut out the finite
Taylor jets used to measure the clean determinantal multiplicities. -/
noncomputable abbrev affineJetPointIdeal {σ : Type*} (x : σ → ℂ) : Ideal (MvPolynomial σ ℂ) :=
  RingHom.ker (MvPolynomial.eval x)

theorem two_distinct_affine_point_ideals_coprime {σ : Type*} (x y : σ → ℂ) (hxy : x ≠ y) :
    IsCoprime (affineJetPointIdeal x) (affineJetPointIdeal y) := by
  classical
  obtain ⟨j,hj⟩ : ∃ j, x j ≠ y j := by
    by_contra! h
    exact hxy (funext h)
  let f : MvPolynomial σ ℂ :=
    (MvPolynomial.X j - MvPolynomial.C (x j)) * MvPolynomial.C ((y j-x j)⁻¹)
  have hx : f ∈ affineJetPointIdeal x := by
    change MvPolynomial.eval x f = 0
    simp [f]
  have hy : 1-f ∈ affineJetPointIdeal y := by
    change MvPolynomial.eval y (1-f) = 0
    simp [f,mul_inv_cancel₀ (sub_ne_zero.mpr hj.symm)]
  apply Ideal.isCoprime_iff_sup_eq.mpr
  apply (Ideal.eq_top_iff_one _).mpr
  have he : f + (1-f) = 1 := by ring
  exact he ▸ Submodule.mem_sup.mpr ⟨f,hx,1-f,hy,rfl⟩

/-- Finite independent affine jets can be interpolated simultaneously.
Every order may be chosen independently; no unproved geometric
transversality or degree-conservation premise is used here. -/
theorem interpolate_finite_affine_jets
    {σ J : Type*} [Fintype J] (p : J → σ → ℂ) (hp : Function.Injective p)
    (k : J → ℕ) (z : ∀ i, MvPolynomial σ ℂ ⧸ (affineJetPointIdeal (p i))^(k i)) :
    ∃ f : MvPolynomial σ ℂ, ∀ i, Ideal.Quotient.mk ((affineJetPointIdeal (p i))^(k i)) f = z i := by
  classical
  let I (i : J) := (affineJetPointIdeal (p i))^(k i)
  have hcop : Pairwise (fun i j => IsCoprime (I i) (I j)) :=
    fun i j hij => (two_distinct_affine_point_ideals_coprime (p i) (p j)
      (fun h => hij (hp h))).pow
  obtain ⟨q,hq⟩ := Ideal.quotientInfToPiQuotient_surj hcop z
  obtain ⟨f,rfl⟩ := Ideal.Quotient.mk_surjective q
  exact ⟨f,fun i => congrFun hq i⟩

#print axioms interpolate_finite_affine_jets
end PPTRank
