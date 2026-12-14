import Suite.FranklV22YZEndpointSharpActual

namespace FranklV22YZExteriorHeldReference
open Finset FranklV22YZEndpointGibbs
open scoped BigOperators
open Classical
variable {A B : Type*} [Fintype A] [Fintype B] [DecidableEq B]

theorem held_kl_injective_push (e : A→B) (E : Function.Injective e) (p q : A→ℝ) :
    KL (push e p) (push e q)=KL p q := by
  let f := fun b=>push e p b*(Real.log (push e p b)-Real.log (push e q b))
  have A (a : A) (w : A→ℝ) : push e w (e a)=w a := by
    unfold push
    rw [sum_filter,sum_eq_single a]
    · simp
    · intro z _ N
      have F : e z≠e a := fun T=>N (E T)
      simp [F]
    · simp
  change (∑ b,f b)=_
  calc
    _ = ∑ b ∈ univ.filter (fun b=>∃ a,e a=b),f b := by
      symm
      apply sum_subset (filter_subset _ _)
      intro b _ N
      have Z : push e p b=0 := by
        unfold push
        rw [sum_filter]
        apply sum_eq_zero
        intro a _
        have W : e a≠b := fun H=>N (mem_filter.mpr ⟨mem_univ _,a,H⟩)
        simp [W]
      simp [f,Z]
    _ = ∑ a,f (e a) := by
      have S : (univ.filter (fun b=>∃ a,e a=b))=univ.image e := by ext b; simp
      rw [S,sum_image (fun _ _ _ _ H=>E H)]
    _ = _ := by
      unfold KL f
      simp_rw [A]

theorem held_kl_equiv_reindex (e : A≃B) (p q : B→ℝ) :
    KL (p∘e) (q∘e)=KL p q := by
  unfold KL
  exact Equiv.sum_comp e (fun a=>p a*(Real.log (p a)-Real.log (q a)))

end FranklV22YZExteriorHeldReference
#print axioms FranklV22YZExteriorHeldReference.held_kl_injective_push
