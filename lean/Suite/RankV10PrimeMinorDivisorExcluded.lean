import Suite.RankV10ActualPDerivAffineLine
import Suite.RankV10SmoothDivisorTangentObstruction
import Suite.RankV10PrimeDivisorGradient
import Suite.RankV10ChooseSmoothDivisorPoint
import Suite.RankV10MaximalMinorsPrimeKernel
import Mathlib.Analysis.Calculus.Deriv.Prod

namespace PPTRank
open MvPolynomial Filter
open scoped Matrix BigOperators Topology
set_option maxHeartbeats 2000000

section
variable {ι j r A B E E' : Type*} [Fintype ι] [Fintype j] [DecidableEq j] [Fintype r]
  [NormedAddCommGroup A] [NormedSpace ℂ A] [NormedAddCommGroup B] [NormedSpace ℂ B]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup E'] [InnerProductSpace ℂ E']

/-- No prime factor is common to all maximal minors of the actual
moving zero-fiber Gram matrix. The rank-one obstruction is on the
full original first space and the candidate second vector is genuine. -/
theorem actual_zero_fiber_maximal_minors_have_no_common_prime
    (C : A →L[ℂ] B →L[ℂ] E) (Cp : A → B → E')
    (cross : CrossGram (fun a b => C a b) Cp)
    (U : Submodule ℂ A)
    (H : (ι→ℂ) →L[ℂ] A) (K : (j→ℂ) →L[ℂ] B) (T : (r→ℂ) →L[ℂ] E)
    (N : Matrix r j (MvPolynomial ι ℂ)) (injK : Function.Injective K)
    (actual : ∀ a b, C (H a) (K b) = T ((N.map (eval a)) *ᵥ b))
    (cover : ∀ x : A, ∃ u ∈ U, ∃ a, x=u+H a)
    (old : ∀ u∈U, ∀ b, C u (K b)=0)
    (fullB : ∀ b, (∀ a, C a b=0) → b=0)
    (noOne : ∀ b : B, b≠0 → Module.finrank ℂ (LinearMap.range (C.flip b).toLinearMap)≠1)
    (p : MvPolynomial ι ℂ) (hp : Prime p) :
    ¬(∀ J : j ↪ r, p ∣ (N.submatrix J id).det) := by
  classical
  intro shares
  obtain ⟨b,⟨l,hl⟩,hb⟩ := all_maximal_minors_divisible_gives_nontrivial_kernel_mod_prime
    N p hp shares
  choose q hq using hb
  obtain ⟨i,hi⟩ := complex_prime_divisor_has_gradient_not_divisible p hp
  obtain ⟨a,haP,haB,haG⟩ := prime_hypersurface_has_point_avoiding_kernel_and_gradient p (b l) hp i hl hi
  let evB (x : ι→ℂ) : j→ℂ := fun k => eval x (b k)
  let evQ (x : ι→ℂ) : r→ℂ := fun k => eval x (q k)
  have fact : ∀ x, C (H x) (K (evB x)) = eval x p • T (evQ x) := by
    intro x
    rw [actual,←map_smul]
    congr 1
    funext k
    simp only [evB,evQ,Pi.smul_apply,smul_eq_mul]
    change (N.map (eval x) *ᵥ (eval x ∘ b)) k = eval x p * eval x (q k)
    rw [← RingHom.map_mulVec, hq k,eval_mul]
  let b₀ := K (evB a)
  have bne : b₀≠0 := by
    intro h
    have z : evB a=0 := injK (h.trans (map_zero K).symm)
    exact haB (congrFun z l)
  let L (d : ι→ℂ) : ℂ := polynomialDirectionalDiff p a d
  let d₀ : ι→ℂ := Pi.single i 1
  have ld₀ : L d₀ ≠ 0 := by
    have E : L d₀ = eval a (pderiv i p) := by
      simp [L,polynomialDirectionalDiff,d₀,Pi.single_apply,ite_mul]
    exact E ▸ haG
  have DD (d : ι→ℂ) (hd : L d = 0) : C (H d) b₀=0 := by
    let path (t : ℂ) : ι→ℂ := fun n => a n+t*d n
    have DB : HasDerivAt (fun t => evB (path t))
        (fun k => polynomialDirectionalDiff (b k) a d) 0 :=
      hasDerivAt_pi.mpr (fun k => polynomial_directional_diff_on_actual_line (b k) a d)
    have DQ : HasDerivAt (fun t => evQ (path t))
        (fun k => polynomialDirectionalDiff (q k) a d) 0 :=
      hasDerivAt_pi.mpr (fun k => polynomial_directional_diff_on_actual_line (q k) a d)
    have DP : HasDerivAt (fun t => eval (path t) p) 0 0 := by
      simpa only [←hd,L] using polynomial_directional_diff_on_actual_line p a d
    have Hpath (t : ℂ) : path t = a+t•d := by
      funext k
      rfl
    have feq : (fun t => C (H a+t•H d) (K (evB (path t)))) =ᶠ[𝓝 0]
        fun t => eval (path t) p • T (evQ (path t)) := by
      filter_upwards [] with t
      have Ht : H (path t)=H a+t•H d := by rw [Hpath,map_add,map_smul]
      simpa only [Ht] using fact (path t)
    have c := zero_divisor_tangent_annihilates_second C Cp cross (H a) (H d)
      (fun t => K (evB (path t))) (fun t => T (evQ (path t))) (fun t => eval (path t) p)
      (K.hasFDerivAt.comp_hasDerivAt _ DB) (T.hasFDerivAt.comp_hasDerivAt _ DQ) DP
      (by simpa [path] using haP) feq
    simpa [path,b₀] using c
  let w := C (H d₀) b₀
  have sp (x : A) : ∃ c : ℂ,C x b₀=c•w := by
    obtain ⟨u,hu,d,rfl⟩ := cover x
    let c := L d / L d₀
    have hom : L (d-c•d₀) = L d-c*L d₀ := by
      dsimp [L,polynomialDirectionalDiff]
      simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,sub_mul,Finset.sum_sub_distrib,Finset.mul_sum,mul_assoc]
    have z := DD (d-c•d₀) (by rw [hom,div_mul_cancel₀ _ ld₀,sub_self])
    refine ⟨c,?_⟩
    simp only [map_sub,map_smul,ContinuousLinearMap.sub_apply,ContinuousLinearMap.smul_apply,
      sub_eq_zero] at z
    simpa only [map_add,ContinuousLinearMap.add_apply,old u hu (evB a),zero_add,w,b₀] using z
  have ww : w≠0 := by
    intro w0
    apply bne
    apply fullB
    intro x
    obtain ⟨c,hc⟩ := sp x
    simpa [w0] using hc
  apply noOne b₀ bne
  have er : LinearMap.range (C.flip b₀).toLinearMap = ℂ ∙ w := by
    apply le_antisymm
    · rintro _ ⟨x,rfl⟩
      obtain ⟨c,hc⟩ := sp x
      change C x b₀ ∈ _
      rw [hc]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
    · apply Submodule.span_le.mpr
      intro y hy
      have eq : y=w := hy
      rw [eq]
      exact ⟨H d₀,rfl⟩
  rw [er]
  exact finrank_span_singleton ww

end
end PPTRank

#print axioms PPTRank.actual_zero_fiber_maximal_minors_have_no_common_prime
