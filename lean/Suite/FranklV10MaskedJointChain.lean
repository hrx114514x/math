import Suite.FranklV10MaskedInformation
import Suite.FranklV10MaskedCoarsenTower

namespace FranklV10MaskedJointChain
open Finset FranklV10Coupling FranklV10MaskedConstants FranklV10MaskedConcreteChain
open FranklV10MaskedCoarsen FranklV10MaskedCoarsenTower FranklV10MaskedChain
noncomputable section
variable {W A : Type*} [Fintype A] [DecidableEq A]
local instance historyDecEq (k : ℕ) : DecidableEq (History k) := Classical.decEq _

def obsEntropy (S : Finset W) (p : W→ℝ) (g : W→A) : ℝ :=
  ∑ a : A, entropyTerm (fiberMass S p g a)

def jointPrefix (S : Finset W) (p : W→ℝ) (g : W→A) (bit : W→ℕ→Bool) (k : ℕ) : ℝ :=
  obsEntropy S p (fun w => (g w,trace bit k w))

theorem joint_prefix_zero (S : Finset W) (p : W→ℝ) (g : W→A) (bit : W→ℕ→Bool) :
    jointPrefix S p g bit 0=obsEntropy S p g := by
  unfold jointPrefix obsEntropy
  rw [Fintype.sum_prod_type]
  apply sum_congr rfl
  intro a _
  have hh (u : History 0) : fiberMass S p (fun w => (g w,trace bit 0 w)) (a,u) =
      fiberMass S p g a := by
    change Unit at u
    cases u
    unfold fiberMass
    congr 1
    ext w
    simp [trace]
  simp_rw [hh]
  change (∑ _ : Unit,entropyTerm (fiberMass S p g a))=_
  simp

theorem joint_prefix_succ (S : Finset W) (p : W→ℝ) (g : W→A) (bit : W→ℕ→Bool)
    (hp : ∀ w∈S,0≤p w) (k : ℕ) :
    jointPrefix S p g bit (k+1)-jointPrefix S p g bit k =
      conditionalEntropy S p (fun w => bit w k) (fun w => (g w,trace bit k w)) := by
  let f := fun w => (g w,trace bit k w)
  let a := fiberMass (S.filter (fun w => bit w k=true)) p f
  let b := fiberMass (S.filter (fun w => bit w k=false)) p f
  have hsplit (j : A×History k) : fiberMass S p f j=a j+b j := by
    unfold a b fiberMass
    simp_rw [sum_filter]
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro w _
    by_cases hf : f w=j <;> cases hb : bit w k <;> simp [hf,hb]
  have htail (v : Bool) (j : A×History k) :
      fiberMass S p (fun w => (g w,trace bit (k+1) w)) (j.1,(j.2,v)) =
      fiberMass (S.filter (fun w => bit w k=v)) p f j := by
    unfold fiberMass
    have he :
        S.filter (fun w => (g w,trace bit (k+1) w)=(j.1,(j.2,v))) =
        (S.filter (fun w => bit w k=v)).filter (fun w => f w=j) := by
      ext w
      rcases j with ⟨a',b'⟩
      simp only [mem_filter]
      change (_ ∧ (g w,(trace bit k w,bit w k))=(a',(b',v))) ↔
        (_ ∧ bit w k=v) ∧ (g w,trace bit k w)=(a',b')
      simp only [Prod.mk.injEq]
      tauto
    rw [he]
  have hnext : jointPrefix S p g bit (k+1)=
      ∑ j : A×History k,(entropyTerm (a j)+entropyTerm (b j)) := by
    unfold jointPrefix obsEntropy
    change (∑ j : A×(History k×Bool),entropyTerm (fiberMass S p (fun w => (g w,trace bit (k+1) w)) j))=_
    rw [Fintype.sum_prod_type,Fintype.sum_prod_type]
    apply sum_congr rfl
    intro j _
    rw [Fintype.sum_prod_type]
    apply sum_congr rfl
    intro h _
    rw [Fintype.sum_bool,htail true (j,h),htail false (j,h)]
  have ha (j : A×History k) : 0≤a j :=
    mass_nonneg _ _ _ _ (fun w hw => hp w (mem_filter.mp hw).1)
  have hb (j : A×History k) : 0≤b j :=
    mass_nonneg _ _ _ _ (fun w hw => hp w (mem_filter.mp hw).1)
  rw [hnext,entropy_binary_chain univ a b (fun j _ => ha j) (fun j _ => hb j)]
  simp_rw [← hsplit]
  unfold jointPrefix obsEntropy conditionalEntropy
  change (_+_)-(∑ j : A×History k,entropyTerm (fiberMass S p f j))=_
  ring

/-- Full conditional Shannon chain identity in an actual Boolean word
with arbitrary additional finite observation. -/
theorem joint_prefix_chain (S : Finset W) (p : W→ℝ) (g : W→A) (bit : W→ℕ→Bool)
    (hp : ∀ w∈S,0≤p w) (n : ℕ) :
    jointPrefix S p g bit n=obsEntropy S p g+
      ∑ k∈range n,conditionalEntropy S p (fun w => bit w k) (fun w => (g w,trace bit k w)) := by
  simp_rw [← joint_prefix_succ S p g bit hp]
  rw [sum_range_sub,joint_prefix_zero]
  ring

end
end FranklV10MaskedJointChain
#print axioms FranklV10MaskedJointChain.joint_prefix_chain
