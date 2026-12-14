import Suite.PPTActivationForwardProjector
import Suite.PPTActivationForwardNormBridge
import Suite.PPTV24FlagBathCP
import Suite.PPTV24QuantSourceArrays
namespace PPTActivationForward
open LeanSuite.PPTSlot (pairOuter quadSize)
open PPTActivationEffects
open scoped Matrix Matrix.L2OpNorm ComplexOrder BigOperators
noncomputable section
set_option maxHeartbeats 1800000
local notation "A" => Fin 2

theorem two_nearly_orthogonal_forbidden_lines_sharp (c : ℝ) (hc : 1/2<c) :
    ∃ Q : A→Matrix A A ℂ,(∀ i,OrthogonalProjection (Q i)) ∧
      ‖∑ i : A,(1/2:ℂ)•Q i‖≤c ∧ ¬∃ E,IsExclusion Q E := by
  let t : ℝ := min (c-1/2) (1/2)
  have tp : 0<t := lt_min (by linarith) (by norm_num)
  have t1 : t≤1 := (min_le_right _ _).trans (by norm_num)
  have tc : t≤c-1/2 := min_le_left _ _
  let s : ℝ := Real.sqrt (1-t^2)
  have s0 : 0≤s := Real.sqrt_nonneg _
  have ss : s^2=1-t^2 := Real.sq_sqrt (sub_nonneg.mpr (pow_le_one₀ tp.le t1))
  let u : A→ℂ := ![1,0]
  let v : A→ℂ := ![(t:ℂ),(s:ℂ)]
  let Q : A→Matrix A A ℂ := ![pairOuter u u,pairOuter v v]
  have uu : quadSize u=1 := by simp [quadSize,Fin.sum_univ_two,u]
  have vv : quadSize v=1 := by
    simp only [quadSize,Fin.sum_univ_two,v,Matrix.cons_val_zero,Matrix.cons_val_one,Complex.normSq_ofReal]
    nlinarith only [ss]
  have U := alice_outer_algebra u uu
  have V := alice_outer_algebra v vv
  have proj (i : A) : OrthogonalProjection (Q i) := by
    fin_cases i
    · exact U
    · exact V
  let M := ∑ i : A,(1/2:ℂ)•Q i
  have pM : M.PosSemidef := by
    apply LeanSuite.PPTSlot.quant_source_psd_finite_sum
    intro i _
    have p : (Q i).PosSemidef := by
      simpa only [(proj i).1.eq,(proj i).2] using Matrix.posSemidef_conjTranspose_mul_self (Q i)
    simpa only [Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat] using
      PPTActivationEffects.nonneg_smul p (by norm_num : (0:ℝ)≤1/2)
  let z : A→ℂ := ![((Real.sqrt (1-t):ℝ):ℂ),((-Real.sqrt (1+t):ℝ):ℂ)]
  have zz (i j : A) : (pairOuter z z) i j=(z i)*(z j) := by
    have real (k : A) : star (z k)=z k := by fin_cases k <;> simp [z]
    simp only [pairOuter,real]
  have h1 : (Real.sqrt (1-t))^2=1-t := Real.sq_sqrt (sub_nonneg.mpr t1)
  have h2 : (Real.sqrt (1+t))^2=1+t := Real.sq_sqrt (by positivity)
  have h3 : Real.sqrt (1-t)*Real.sqrt (1+t)=s := by
    rw [←Real.sqrt_mul (sub_nonneg.mpr t1)]
    congr 1
    ring
  have h3' : Real.sqrt (1+t)*Real.sqrt (1-t)=s := by rw [mul_comm,h3]
  have fact :
      (((1+t)/2:ℝ):ℂ)•(1:Matrix A A ℂ)-M=((t/2:ℝ):ℂ)•pairOuter z z := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [M,Q,u,v,z,Fin.sum_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one,
        Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,pairOuter,
        Matrix.one_apply,Fin.zero_eta,Complex.star_def,Complex.conj_ofReal,Complex.ofReal_add,
        Complex.ofReal_one,Complex.ofReal_div,Complex.ofReal_ofNat,Complex.ofReal_neg,
        star_one,star_zero,mul_zero,zero_mul,mul_one,if_pos rfl,sub_zero]
    all_goals
      apply Complex.ext
      · simp [Complex.mul_re,Complex.div_re,Complex.mul_im,Complex.div_im,Complex.add_re,
          Complex.sub_re,←pow_two,←Complex.ofReal_pow,Complex.ofReal_re,h1,h2,ss,h3,h3'] <;> ring
      · simp [Complex.mul_re,Complex.div_re,Complex.mul_im,Complex.div_im,Complex.add_im,Complex.sub_im]
  have fpos : ((((1+t)/2:ℝ):ℂ)•(1:Matrix A A ℂ)-M).PosSemidef := by
    rw [fact]
    exact PPTActivationEffects.nonneg_smul (LeanSuite.PPTSlot.flag_outer_psd z) (by positivity)
  refine ⟨Q,proj,((matrix_positive_operator_cap_iff M pM ((1+t)/2) (by positivity)).2 fpos).trans
    (by linarith only [tp,tc]),?_⟩
  rintro ⟨E,e⟩
  have e0 : E 0 0 0=0 := by
    have h := congrFun (congrFun (e.2.2 (0:A)) (0:A)) (0:A)
    simpa [Q,u,pairOuter,Matrix.mul_apply,Fin.sum_univ_two] using h
  have eo : E 0 0 1=0 := by
    have h := congrFun (congrFun (e.2.2 (0:A)) (1:A)) (0:A)
    have h' : E 0 1 0=0 := by
      simpa [Q,u,pairOuter,Matrix.mul_apply,Fin.sum_univ_two] using h
    have hs := congrFun (congrFun (e.1 (0:A)).1 (0:A)) (1:A)
    simpa [Matrix.conjTranspose_apply,h'] using hs.symm
  have e1 : E 1 0 0=1 := by
    have h := congrFun (congrFun e.2.1 (0:A)) (0:A)
    simpa [Fin.sum_univ_two,Matrix.one_apply,e0] using h
  have e2 : E 1 0 1=0 := by
    have h := congrFun (congrFun e.2.1 (0:A)) (1:A)
    simpa [Fin.sum_univ_two,Matrix.one_apply,eo] using h
  have h := congrFun (congrFun (e.2.2 (1:A)) (0:A)) (0:A)
  have h' : ((t:ℂ)*(t:ℂ))=0 := by
    simpa [Q,v,pairOuter,Matrix.mul_apply,Fin.sum_univ_two,e1,e2] using h
  have TN : (t:ℂ)≠0 := by exact_mod_cast tp.ne'
  exact (mul_ne_zero TN TN) h'

#print axioms two_nearly_orthogonal_forbidden_lines_sharp
end
end PPTActivationForward
