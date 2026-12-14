import Suite.RankV10HomogeneousScaleEquivalence
import Mathlib.Analysis.Complex.Polynomial.Basic

open scoped Polynomial
namespace PPTRank
set_option maxHeartbeats 1400000

private theorem homogeneous_eval_smul {σ : Type*} {f : MvPolynomial σ ℂ} {d : ℕ}
    (hf : f.IsHomogeneous d) (c : ℂ) (x : σ → ℂ) :
    MvPolynomial.eval (c • x) f = c^d * MvPolynomial.eval x f := by
  let L := (Polynomial.evalRingHom c).comp (Polynomial.mapRingHom (MvPolynomial.eval x))
  have hL : L.comp (scaleAllPolyVars σ ℂ) = MvPolynomial.eval (c • x) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [L,scaleAllPolyVars,RingHom.comp_apply]
    · intro i
      simp [L,scaleAllPolyVars,RingHom.comp_apply,Pi.smul_apply,smul_eq_mul] <;> exact mul_comm _ _
  rw [← hL, RingHom.comp_apply, (isHomogeneous_iff_scale_all_variables _ _).mp hf]
  simp [L,RingHom.comp_apply] <;> exact mul_comm _ _

private theorem polynomial_constant_of_no_complex_root (q : ℂ[X])
    (h : ∀ t : ℂ, q.eval t ≠ 0) : q = Polynomial.C (q.eval 1) := by
  have hn : q.natDegree = 0 := by
    by_contra hh
    have hp : 0 < q.degree := Polynomial.natDegree_pos_iff_degree_pos.mp (Nat.pos_of_ne_zero hh)
    obtain ⟨z,hz⟩ := Complex.exists_root hp
    exact h z hz
  have he := Polynomial.eq_C_of_natDegree_eq_zero hn
  conv_rhs => rw [he,Polynomial.eval_C]
  exact he

/-- A positive degree homogeneous polynomial has a nonzero zero on any
actual projective line, expressed by its two independent generators.
This only uses the complex univariate fundamental theorem of algebra. -/
theorem positive_homogeneous_has_zero_on_projective_line
    {σ : Type*} {f : MvPolynomial σ ℂ} {d : ℕ}
    (hf : f.IsHomogeneous d) (hd : 0 < d)
    (u v : σ → ℂ) (hu : ∀ t : ℂ, u + t • v ≠ 0) (hv : ∀ t : ℂ, t • u + v ≠ 0) :
    ∃ w : σ → ℂ, w ≠ 0 ∧ MvPolynomial.eval w f = 0 ∧
      ∃ r s : ℂ, w = r • u + s • v := by
  by_contra! hn
  have h₁ (t : ℂ) : MvPolynomial.eval (u + t • v) f ≠ 0 :=
    fun h => hn _ (hu t) h 1 t (by simp)
  have h₂ (t : ℂ) : MvPolynomial.eval (t • u + v) f ≠ 0 :=
    fun h => hn _ (hv t) h t 1 (by simp)
  let p := MvPolynomial.eval₂Hom Polynomial.C (fun i => Polynomial.C (u i) + Polynomial.X * Polynomial.C (v i)) f
  let q := MvPolynomial.eval₂Hom Polynomial.C (fun i => Polynomial.X * Polynomial.C (u i) + Polynomial.C (v i)) f
  have hp (t : ℂ) : p.eval t = MvPolynomial.eval (u + t • v) f := by
    let M := MvPolynomial.eval₂Hom Polynomial.C
      (fun i => Polynomial.C (u i) + Polynomial.X * Polynomial.C (v i))
    have he : (Polynomial.evalRingHom t).comp M = MvPolynomial.eval (u+t • v) := by
      apply MvPolynomial.ringHom_ext <;> intro i <;>
        simp [M,RingHom.comp_apply,Pi.smul_apply,smul_eq_mul] <;> exact mul_comm _ _
    exact congrArg (fun B : MvPolynomial σ ℂ →+* ℂ => B f) he
  have hq (t : ℂ) : q.eval t = MvPolynomial.eval (t • u + v) f := by
    let M := MvPolynomial.eval₂Hom Polynomial.C
      (fun i => Polynomial.X * Polynomial.C (u i) + Polynomial.C (v i))
    have he : (Polynomial.evalRingHom t).comp M = MvPolynomial.eval (t • u+v) := by
      apply MvPolynomial.ringHom_ext <;> intro i <;>
        simp [M,RingHom.comp_apply,Pi.smul_apply,smul_eq_mul] <;> exact mul_comm _ _
    exact congrArg (fun B : MvPolynomial σ ℂ →+* ℂ => B f) he
  have hpc := polynomial_constant_of_no_complex_root p (fun t => hp t ▸ h₁ t)
  have hqc := polynomial_constant_of_no_complex_root q (fun t => hq t ▸ h₂ t)
  have ep (t : ℂ) : MvPolynomial.eval (u + t • v) f = MvPolynomial.eval (u + v) f := by
    rw [← hp t,show p.eval t = p.eval 1 from by rw [hpc]; simp]
    simpa using hp 1
  have eq (t : ℂ) : MvPolynomial.eval (t • u + v) f = MvPolynomial.eval (u + v) f := by
    rw [← hq t,show q.eval t = q.eval 1 from by rw [hqc]; simp]
    simpa using hq 1
  have ee : u + (2 : ℂ) • v = (2 : ℂ) • ((1/2 : ℂ) • u + v) := by
    rw [smul_add,smul_smul]
    norm_num
  have eh := homogeneous_eval_smul hf 2 ((1/2 : ℂ) • u + v)
  rw [← ee, ep 2, eq (1/2)] at eh
  have hm : (2 : ℂ)^d = 1 := by
    apply mul_right_cancel₀ (by simpa using h₁ 1)
    simpa using eh.symm
  have hr : (2 : ℝ)^d = 1 := by exact_mod_cast hm
  exact (ne_of_gt (one_lt_pow₀ (by norm_num : (1:ℝ) < 2) hd.ne')) hr

#print axioms positive_homogeneous_has_zero_on_projective_line
end PPTRank
