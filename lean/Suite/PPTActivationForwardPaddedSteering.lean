import Suite.PPTActivationFiniteGame
namespace PPTActivationForward
open PPTActivationFiniteGame PPTActivationEffects PPTActivationSteering
open scoped Matrix Matrix.L2OpNorm ComplexOrder BigOperators
noncomputable section
variable {A B X O : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype X] [Fintype O]

theorem first_stage_steering_with_padding (R : Matrix (A×B) (A×B) ℂ) (pR : R.PosSemidef)
    (Q : X→O→Matrix A A ℂ) (ort : ∀ x w, OrthogonalProjection (Q x w))
    (p : X→O→ℝ) (pP : ∀ x w,0≤p x w) (psum : ∀ x,∑ w,p x w=1)
    (small : ∀ x,‖∑ w,(p x w:ℂ)•Q x w‖<1/6)
    (pad : ∀ x w,p x w=0→Q x w=1)
    (exclude : ∀ y : B→ℂ,y≠0→∃ x : X,∀ w,0<p x w→
      ∃ v : B→ℂ,star v ⬝ᵥ y≠0 ∧
        ∀ z,Q x w*ᵥz=0→R*ᵥPPTProductKernel.tensor z v=0) :
    ∃ U : X→O→Matrix A A ℂ, (∀ x,POVM (U x)) ∧
      ∀ f : X→O,∀ y : B→ℂ,(∀ x,y∈Set.range (conditional R (U x (f x))).mulVec)→y=0 := by
  classical
  have H (x : X) : ∃ U, IsExclusion (Q x) U :=
    PPTActivationEuclidean.matrix_explicit_exclusion (p x) (pP x) (psum x) (Q x) (ort x) (small x)
  choose U hU using H
  refine ⟨U,fun x=>⟨(hU x).1,(hU x).2.1⟩,?_⟩
  intro f y yr
  by_contra yn
  obtain ⟨x,e⟩:=exclude y yn
  by_cases z : p x (f x)=0
  · have h := (hU x).2.2 (f x)
    rw [pad x (f x) z,Matrix.mul_one] at h
    have W : conditional R (0 : Matrix A A ℂ)=0 := by
      ext i j
      simp [conditional]
    obtain ⟨w,hw⟩ := yr x
    rw [h,W,Matrix.zero_mulVec] at hw
    exact yn hw.symm
  · obtain ⟨v,ne,ker⟩:=e (f x) (lt_of_le_of_ne (pP x (f x)) (Ne.symm z))
    exact conditional_excludes R pR.1 (Q x (f x)) (U x (f x)) (ort x (f x)).1
      ((hU x).1 (f x)).1 ((hU x).2.2 (f x)) v y ker ne (yr x)

#print axioms first_stage_steering_with_padding
end
end PPTActivationForward
