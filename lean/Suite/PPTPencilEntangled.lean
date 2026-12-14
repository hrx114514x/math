import Suite.PPTPencilSpan
import Suite.PPTStateRank
import Suite.PPTLinks

open scoped BigOperators Matrix

namespace PPTPencilEntangled
open PPTPencilKernel PPTPencilRoots PPTPencilSpan PPTPencilData PPTStateCertificate

noncomputable def statePaired : Matrix (A × B) (A × B) ℂ :=
  stateC.submatrix bp bp

private theorem nonzero_state : statePaired ≠ 0 := by
  intro h
  have h0 : stateC = 0 := by
    ext i j
    simpa [statePaired] using congr_fun (congr_fun h (bp.symm i)) (bp.symm j)
  have hr := state_rank
  rw [h0, Matrix.rank_zero] at hr
  omega

private theorem tensor_membership (x : ℝ) (hx : eval x p = 0) :
    statePaired.mulVec (PPTProductKernel.tensor
      (fun i : A => ((eval x (leftPoly i) : ℝ) : ℂ))
      (fun j : B => ((eval x (rightPoly j) : ℝ) : ℂ))) = 0 := by
  have hmap (w : IP) : eval (x:ℂ) w = (↑(eval x w : ℝ) : ℂ) :=
    (eval_map Complex.ofRealHom x w).symm
  have hx' : eval (x:ℂ) p = 0 := by rw [hmap, hx, Complex.ofReal_zero]
  funext i
  have h := congrFun (kills_root_direction (x:ℂ) hx') (bp i)
  change (∑ k : I, stateC (bp i) k * eval (x:ℂ) (direction k)) = 0 at h
  rw [← Equiv.sum_comp bp] at h
  change (∑ j : A × B, stateC (bp i) (bp j) *
    (((eval x (leftPoly j.1) : ℝ):ℂ)*((eval x (rightPoly j.2) : ℝ):ℂ))) = 0
  convert h using 1
  apply Finset.sum_congr rfl
  intro j _
  have hfac := direction_factor (x:ℂ) j.1 j.2
  rw [hfac, hmap, hmap]

/-- The actual 6-by-10 Choi state is entangled over the complex numbers,
not merely PPT. Its kernel has 15 product directions whose two local
families meet the exact 6- and 10-element spanning tests. -/
theorem supplied_state_not_separable : ¬ PPTProductKernel.Sep statePaired := by
  obtain ⟨roots,_,hroots⟩ := fifteen_roots
  apply PPTProductKernel.not_sep_of_two_sided_span 6 10 statePaired nonzero_state
    (rootVector leftPoly roots) (rootVector rightPoly roots) (by decide)
  · exact actual_left_span roots (fun i => (hroots i).1)
  · exact actual_right_span roots (fun i => (hroots i).1)
  · intro i
    exact tensor_membership (roots i) (hroots i).2

private theorem same_index (i : A × B) : PPTLinks.pack i = bp i := by
  apply Fin.ext
  change i.1.val*10+i.2.val = i.2.val+10*i.1.val
  omega

/-- The same two PPT links certified in the earlier bundle have a
nonseparable composite Choi matrix. -/
theorem two_ppt_links_entangled_choi :
    ¬ PPTProductKernel.Sep
      (PPTChoi.choi ((PPTLinks.ofChoi PPTLinks.GC).comp (PPTLinks.ofChoi PPTLinks.FC))) := by
  obtain ⟨_,_,_,_,h⟩ := PPTLinks.verified_two_links
  have hm : Matrix.of (fun i j : A × B => stateC (PPTLinks.pack i) (PPTLinks.pack j)) =
      statePaired := by
    ext i j
    simp [statePaired,same_index]
  rw [h,hm]
  exact supplied_state_not_separable

#print axioms two_ppt_links_entangled_choi
#print axioms supplied_state_not_separable

end PPTPencilEntangled
