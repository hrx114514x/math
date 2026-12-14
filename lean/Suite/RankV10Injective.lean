import Suite.RankV10Simultaneous
import Suite.RankResidualShift
import Mathlib.LinearAlgebra.Determinant

open scoped Matrix BigOperators Polynomial
namespace PPTRank
open Matrix Polynomial
set_option maxHeartbeats 2500000

/-- A nonzero complex polynomial cannot vanish at every real point. -/
theorem exists_real_eval_ne_zero (P : ℂ[X]) (hP : P ≠ 0) :
    ∃ t : ℝ, P.eval (t : ℂ) ≠ 0 := by
  apply Classical.byContradiction
  intro h
  apply hP
  apply Polynomial.eq_of_infinite_eval_eq P 0
  refine (Set.infinite_range_of_injective Complex.ofReal_injective).mono ?_
  rintro z ⟨t,rfl⟩
  exact (not_ne_iff.mp (fun ht => h ⟨t,ht⟩)).trans (by simp)

/-- The finite externally indexed blocks can all be made nonnormal at
the same actual first argument where a bilinear family's second slice
is injective. The extra condition is imposed by the determinant of
a fixed left inverse composed with the slice. -/
theorem exists_simultaneously_nonnormal_injective
    {H V W ι : Type*} [AddCommGroup H] [Module ℂ H]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup W] [Module ℂ W] [Fintype ι]
    (C₀ : H →ₗ[ℂ] V →ₗ[ℂ] W) (n : ι → Type*) [∀ i, Fintype (n i)]
    (M : ∀ i, H →ₗ[ℂ] Matrix (n i) (n i) ℂ)
    (good : ∃ x, Function.Injective (C₀ x))
    (hit : ∀ i, ∃ h, (M i h)ᴴ * M i h ≠ M i h * (M i h)ᴴ) :
    ∃ h, Function.Injective (C₀ h) ∧
      ∀ i, (M i h)ᴴ * M i h ≠ M i h * (M i h)ᴴ := by
  classical
  obtain ⟨x,hx⟩ := good
  obtain ⟨y,hy⟩ := exists_simultaneously_nonnormal n M hit
  obtain ⟨L,hL⟩ := (C₀ x).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hx)
  let b := Module.finBasis ℂ V
  let U := LinearMap.toMatrix b b (L.comp (C₀ x))
  let Wm := LinearMap.toMatrix b b (L.comp (C₀ (y - x)))
  let Pm : Matrix (Fin (Module.finrank ℂ V)) (Fin (Module.finrank ℂ V)) ℂ[X] :=
    fun p q => C (U p q) + X * C (Wm p q)
  let Q : ℂ[X] := Pm.det
  have hQ (t : ℝ) : Q.eval (t : ℂ) =
      LinearMap.det (L.comp (C₀ (x + (t : ℂ) • (y-x)))) := by
    rw [show Q.eval (t : ℂ) = (Polynomial.evalRingHom (t : ℂ)) Pm.det by rfl,
      RingHom.map_det, ← LinearMap.det_toMatrix b]
    congr 1
    rw [map_add, map_smul, LinearMap.comp_add, LinearMap.comp_smul, map_add, map_smul]
    ext p q
    simp [Pm, U, Wm, Matrix.map_apply, Matrix.smul_apply]
    exact mul_comm _ _
  have hQ0 : Q.eval 0 = 1 := by
    simpa [hL, LinearMap.det_id] using hQ 0
  have hQne : Q ≠ 0 := by
    intro h
    simp [h] at hQ0
  let Δ (i : ι) (h : H) := (M i h)ᴴ * M i h - M i h * (M i h)ᴴ
  have hex (i : ι) : ∃ p q, Δ i y p q ≠ 0 := by
    apply Classical.byContradiction
    intro hall
    apply sub_ne_zero.mpr (hy i)
    ext p q
    exact not_ne_iff.mp (fun h => hall ⟨p,q,h⟩)
  choose p q hpq using hex
  let E (i : ι) :=
    let A := M i x
    let B := M i (y - x)
    Aᴴ*B + Bᴴ*A - (A*Bᴴ + B*Aᴴ)
  let R (i : ι) : ℂ[X] :=
    C (Δ i x (p i) (q i)) + X * C (E i (p i) (q i)) +
      X^2 * C (Δ i (y-x) (p i) (q i))
  have hR (i : ι) (t : ℝ) : (R i).eval (t : ℂ) =
      Δ i (x + (t : ℂ) • (y-x)) (p i) (q i) := by
    simp only [R, eval_add, eval_mul, eval_pow, eval_X, eval_C, Δ, map_add, map_smul,
      self_commutator_real_line, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    rfl
  have hRne (i : ι) : R i ≠ 0 := by
    intro hz
    have h := hR i 1
    exact hpq i (by simpa [hz] using h.symm)
  let T : ℂ[X] := Q * ∏ i, R i
  have hT : T ≠ 0 := mul_ne_zero hQne
    (Finset.prod_ne_zero_iff.mpr (fun i _ => hRne i))
  obtain ⟨t,ht⟩ := exists_real_eval_ne_zero T hT
  let h := x + (t : ℂ) • (y - x)
  change (Polynomial.evalRingHom (t : ℂ)) (Q * ∏ i, R i) ≠ 0 at ht
  rw [map_mul, map_prod] at ht
  have hdet : LinearMap.det (L.comp (C₀ h)) ≠ 0 := by
    intro h0
    exact ht (by rw [show (Polynomial.evalRingHom (t : ℂ)) Q = 0 from (hQ t).trans h0,
      zero_mul])
  have hinj : Function.Injective (C₀ h) := by
    have hJ : Function.Injective (L.comp (C₀ h)) := by
      -- Nonzero determinant is precisely the invertibility of a finite endomorphism.
      exact ((L.comp (C₀ h)).equivOfDetNeZero hdet).injective
    intro u v huv
    exact hJ (congrArg L huv)
  refine ⟨h,hinj,fun i hn => ht ?_⟩
  have hz : (Polynomial.evalRingHom (t : ℂ)) (R i) = 0 := by
    rw [show (Polynomial.evalRingHom (t : ℂ)) (R i) = Δ i h (p i) (q i) from hR i t]
    simp [Δ, hn]
  exact mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ i) hz)

#print axioms exists_real_eval_ne_zero
#print axioms exists_simultaneously_nonnormal_injective
end PPTRank
