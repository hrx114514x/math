import Suite.RankV10GoodSlicePrescribedComplement

open scoped Matrix BigOperators Polynomial
namespace PPTRank
open Matrix Polynomial
set_option maxHeartbeats 2100000

/-- Restricting the real part of a complex polynomial to the real line
is an actual real polynomial. -/
theorem exists_real_part_polynomial (P : ℂ[X]) :
    ∃ R : ℝ[X], ∀ t : ℝ, R.eval t = (P.eval (t : ℂ)).re := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨r,hr⟩ := hp
    obtain ⟨s,hs⟩ := hq
    exact ⟨r+s,fun t=>by simp [hr,hs,Complex.add_re]⟩
  | monomial n c =>
    refine ⟨monomial n c.re,fun t=>?_⟩
    simp only [eval_monomial, ← Complex.ofReal_pow,Complex.mul_re,
      Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]

/-- At one genuine good parameter select one determinant and one real
commutator-entry coordinate per actual external group. -/
theorem actual_good_slice_polynomial_guards
    {A V W σ ι : Type*}
    [AddCommGroup A] [Module ℂ A]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup W] [Module ℂ W]
    [Fintype ι] [Fintype σ]
    (e : Basis σ ℂ A) (C₀ : A →ₗ[ℂ] V →ₗ[ℂ] W)
    (n : ι → Type*) [∀ i, Fintype (n i)]
    (M : ∀ i, A →ₗ[ℂ] Matrix (n i) (n i) ℂ)
    (h : A) (hg : Function.Injective (C₀ h))
    (hN : ∀ i, (M i h)ᴴ * M i h ≠ M i h * (M i h)ᴴ) :
    ∃ f : Option ι → (σ → ℂ) → ℝ, ∃ y : σ → ℂ,
      (∀ i, f i y ≠ 0) ∧
      (∀ i (x : σ → ℂ), ∃ p : ℝ[X], ∀ t : ℝ,
        p.eval t = f i (fun s => x s+(t:ℂ)*(y s-x s))) ∧
      ∀ z, (∀ i, f i z ≠ 0) →
        Function.Injective (C₀ (e.equivFun.symm z)) ∧
        ∀ i, (M i (e.equivFun.symm z))ᴴ * M i (e.equivFun.symm z) ≠
          M i (e.equivFun.symm z) * (M i (e.equivFun.symm z))ᴴ := by
  classical
  obtain ⟨L,hL⟩ := (C₀ h).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hg)
  let Δ (i : ι) (h : A) := (M i h)ᴴ * M i h - M i h * (M i h)ᴴ
  have hex (i : ι) : ∃ (p q : n i) (proj : ℂ →ₗ[ℝ] ℝ), proj (Δ i h p q) ≠ 0 := by
    have hΔ : Δ i h ≠ 0 := sub_ne_zero.mpr (hN i)
    obtain ⟨p,q,hpq⟩ : ∃ p q, Δ i h p q ≠ 0 := by
      apply Classical.byContradiction
      intro hall
      apply hΔ
      ext p q
      exact not_ne_iff.mp (fun hpq => hall ⟨p,q,hpq⟩)
    by_cases hr : (Δ i h p q).re = 0
    · refine ⟨p,q,Complex.imLm,?_⟩
      change (Δ i h p q).im ≠ 0
      intro hi
      exact hpq (Complex.ext (by simpa using hr) (by simpa using hi))
    · exact ⟨p,q,Complex.reLm,hr⟩
  choose p q proj hw using hex
  let F (i : ι) (a : A) := proj i (Δ i a (p i) (q i))
  let d (a : A) := (LinearMap.det (L.comp (C₀ a))).re
  let f (i : Option ι) (z : σ → ℂ) := i.elim (d (e.equivFun.symm z)) (fun j=>F j (e.equivFun.symm z))
  refine ⟨f,e.equivFun h,?_,?_,?_⟩
  · intro i
    cases i with
    | none =>
      change d (e.equivFun.symm (e.equivFun h)) ≠ 0
      rw [LinearEquiv.symm_apply_apply]
      simp [d,hL,LinearMap.det_id]
    | some j =>
      change F j (e.equivFun.symm (e.equivFun h)) ≠ 0
      rw [LinearEquiv.symm_apply_apply]
      exact hw j
  · intro i x
    let a := e.equivFun.symm x
    have hA (t : ℝ) : e.equivFun.symm (fun s=>x s+(t:ℂ)*(e.equivFun h s-x s)) =
        a+(t:ℂ) • (h-a) := by
      apply e.equivFun.injective
      ext s
      simp only [a,LinearEquiv.apply_symm_apply,map_add,map_smul,map_sub,Pi.add_apply,
        Pi.smul_apply,Pi.sub_apply,smul_eq_mul]
    cases i with
    | none =>
      let b := Module.finBasis ℂ V
      let U := LinearMap.toMatrix b b (L.comp (C₀ a))
      let Wm := LinearMap.toMatrix b b (L.comp (C₀ (h-a)))
      let Pm : Matrix (Fin (Module.finrank ℂ V)) (Fin (Module.finrank ℂ V)) ℂ[X] :=
        fun p q => C (U p q) + X * C (Wm p q)
      let Q : ℂ[X] := Pm.det
      have hQ (t : ℝ) : Q.eval (t : ℂ) =
          LinearMap.det (L.comp (C₀ (a + (t : ℂ) • (h-a)))) := by
        rw [show Q.eval (t : ℂ) = (Polynomial.evalRingHom (t : ℂ)) Pm.det by rfl,
          RingHom.map_det, ← LinearMap.det_toMatrix b]
        congr 1
        rw [map_add, map_smul, LinearMap.comp_add, LinearMap.comp_smul, map_add, map_smul]
        ext p q
        simp [Pm, U, Wm, Matrix.map_apply, Matrix.smul_apply]
        exact mul_comm _ _
      obtain ⟨R,hR⟩ := exists_real_part_polynomial Q
      exact ⟨R,fun t=>by rw [hR,hQ]; simp only [f,Option.elim_none,d,hA]⟩
    | some j =>
      let A₀ := M j a
      let B₀ := M j (h-a)
      let D := A₀ᴴ * B₀ + B₀ᴴ * A₀ - (A₀*B₀ᴴ + B₀*A₀ᴴ)
      refine ⟨C (F j a)+X*C (proj j (D (p j) (q j)))+X^2*C (F j (h-a)),?_⟩
      intro t
      have hM : M j (a + (t : ℂ) • (h - a)) = A₀ + (t : ℂ) • B₀ := by rw [map_add,map_smul]
      have hcast (z : ℂ) : ((t : ℂ)^2) • z = (t^2 : ℝ) • z := by simp [Complex.real_smul]
      have hcast1 (z : ℂ) : (t : ℂ) • z = t • z := by simp [Complex.real_smul]
      simp only [f,Option.elim_some,hA,F,Δ]
      rw [hM,self_commutator_real_line]
      simp only [eval_add,eval_mul,eval_pow,eval_X,eval_C,Matrix.add_apply,Matrix.smul_apply,
        hcast,hcast1,map_add,map_smul,smul_eq_mul]
      rfl
  · intro z hz
    have hd : LinearMap.det (L.comp (C₀ (e.equivFun.symm z))) ≠ 0 := by
      intro hh
      apply hz none
      change (LinearMap.det (L.comp (C₀ (e.equivFun.symm z)))).re=0
      rw [hh,Complex.zero_re]
    refine ⟨fun u v huv=>((L.comp (C₀ (e.equivFun.symm z))).equivOfDetNeZero hd).injective
      (congrArg L huv),fun j hn=>hz (some j) ?_⟩
    change proj j (Δ j (e.equivFun.symm z) (p j) (q j))=0
    dsimp only [Δ]
    rw [hn,sub_self,Matrix.zero_apply,map_zero]

#print axioms exists_real_part_polynomial
#print axioms actual_good_slice_polynomial_guards
end PPTRank
