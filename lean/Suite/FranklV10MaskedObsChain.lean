import Suite.FranklV10MaskedJointChain

namespace FranklV10MaskedObsChain
open Finset FranklV10Coupling FranklV10MaskedConstants FranklV10MaskedCoarsen FranklV10MaskedCoarsenTower
open FranklV10MaskedChain FranklV10MaskedJointChain
noncomputable section
variable {W A B : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

theorem observation_entropy_equiv (S : Finset W) (p : W→ℝ) (f : W→A) (e : A≃B) :
    obsEntropy S p (e ∘ f)=obsEntropy S p f := by
  unfold obsEntropy
  symm
  apply Fintype.sum_equiv e
  intro a
  congr 1
  unfold fiberMass
  congr 1
  ext w
  simp [e.injective.eq_iff]

/-- Exact Shannon entropy identity for a general finite observation
and an appended binary coordinate, including zero-probability cells. -/
theorem observation_bit_append (S : Finset W) (p : W→ℝ) (f : W→A) (b : W→Bool)
    (hp : ∀ w∈S,0≤p w) :
    obsEntropy S p (fun w => (f w,b w))=obsEntropy S p f+conditionalEntropy S p b f := by
  let l := fiberMass (S.filter (fun w => b w=true)) p f
  let r := fiberMass (S.filter (fun w => b w=false)) p f
  have hsplit (a : A) : fiberMass S p f a=l a+r a := by
    unfold l r fiberMass
    simp_rw [sum_filter]
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro w _
    by_cases hf : f w=a <;> cases hb : b w <;> simp [hf,hb]
  have he (a : A) (t : Bool) :
      fiberMass S p (fun w => (f w,b w)) (a,t)=fiberMass (S.filter (fun w => b w=t)) p f a := by
    unfold fiberMass
    congr 1
    ext w
    simp only [mem_filter,Prod.mk.injEq]
    tauto
  unfold obsEntropy conditionalEntropy
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_bool,he]
  change (∑ a : A,(entropyTerm (l a)+entropyTerm (r a)))=_
  rw [entropy_binary_chain univ l r
    (fun a _ => mass_nonneg _ _ _ _ (fun w hw => hp w (mem_filter.mp hw).1))
    (fun a _ => mass_nonneg _ _ _ _ (fun w hw => hp w (mem_filter.mp hw).1))]
  simp_rw [← hsplit]
  rfl

/-- Exact symmetry of the conditional binary mutual information
increment, proved from the true finite joint law rather than assumed. -/
theorem conditional_bit_information_symmetry (S : Finset W) (p : W→ℝ)
    (f : W→A) (x z : W→Bool) (hp : ∀ w∈S,0≤p w) :
    conditionalEntropy S p x f-conditionalEntropy S p x (fun w => (f w,z w)) =
      conditionalEntropy S p z f-conditionalEntropy S p z (fun w => (f w,x w)) := by
  let e : (A×Bool)×Bool ≃ (A×Bool)×Bool :=
    ⟨fun w => ((w.1.1,w.2),w.1.2),fun w => ((w.1.1,w.2),w.1.2),fun _ => rfl,fun _ => rfl⟩
  have h := observation_entropy_equiv S p (fun w => ((f w,x w),z w)) e
  change obsEntropy S p (fun w => ((f w,z w),x w))=obsEntropy S p (fun w => ((f w,x w),z w)) at h
  rw [observation_bit_append S p (fun w => (f w,z w)) x hp,observation_bit_append S p (fun w => (f w,x w)) z hp,
    observation_bit_append S p f z hp,observation_bit_append S p f x hp] at h
  linarith only [h]

end
end FranklV10MaskedObsChain
#print axioms FranklV10MaskedObsChain.conditional_bit_information_symmetry
