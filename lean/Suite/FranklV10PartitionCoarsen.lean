import Suite.FranklV10WeightedField

namespace FranklV10PartitionCoarsen
open Finset Real FranklV10WeightedField
open scoped Classical
noncomputable section
variable {X P Q : Type*} [DecidableEq X] [DecidableEq P] [DecidableEq Q]

/-- Merging answers cannot increase a max-over-fiber exponential partition:
choose a genuine maximizing input for each coarser answer and inject its
original answer back into the unmerged finite set. -/
theorem partition_coarsen (S : Finset X) (p : X→P) (q : P→Q) (f : X→ℝ) :
    partition S (q∘p) f ≤ partition S p f := by
  let U := S.image (q∘p)
  let T := S.image p
  let fiber (a : Q) := S.filter (fun x => (q∘p) x=a)
  have hf (a : Q) (ha : a∈U) : (fiber a).Nonempty := by
    obtain ⟨x,hx,he⟩ := mem_image.mp ha
    exact ⟨x,mem_filter.mpr ⟨hx,he⟩⟩
  let best (a : Q) (ha : a∈U) := (exists_mem_eq_sup' (hf a ha) f).choose
  have hb (a : Q) (ha : a∈U) :
      best a ha∈fiber a ∧ (fiber a).sup' (hf a ha) f=f (best a ha) :=
    (exists_mem_eq_sup' (hf a ha) f).choose_spec
  let lift (a : Q) (_ : a∈U) := p (best a ‹a∈U›)
  have hT (a : Q) (ha : a∈U) : lift a ha∈T :=
    mem_image_of_mem _ (mem_filter.mp (hb a ha).1).1
  have hi (a : Q) (ha : a∈U) (b : Q) (hb' : b∈U) (he : lift a ha=lift b hb') : a=b := by
    have h₁ := (mem_filter.mp (hb a ha).1).2
    have h₂ := (mem_filter.mp (hb b hb').1).2
    exact h₁.symm.trans ((congrArg q he).trans h₂)
  let S' := U.attach.image (fun a => lift a.1 a.2)
  have hsub : S'⊆T := by
    intro p hp
    obtain ⟨⟨a,ha⟩,_,rfl⟩ := mem_image.mp hp
    exact hT a ha
  have hmono (a : Q) (ha : a∈U) : profileWeight S (q∘p) f a ≤ profileWeight S p f (lift a ha) := by
    have hh := hb a ha
    have hp : best a ha∈S.filter (fun x => p x=lift a ha) :=
      mem_filter.mpr ⟨(mem_filter.mp hh.1).1,rfl⟩
    have hne : (S.filter (fun x => p x=lift a ha)).Nonempty := ⟨_,hp⟩
    unfold profileWeight
    rw [dif_pos (hf a ha),dif_pos hne,exp_le_exp]
    have heq : (S.filter (fun x => (q∘p) x=a)).sup' (hf a ha) f=f (best a ha) := hh.2
    rw [heq]
    exact le_sup' f hp
  unfold partition
  change (∑ a ∈ U,profileWeight S (q∘p) f a) ≤ ∑ b ∈ T,profileWeight S p f b
  calc
    _ = ∑ a ∈ U.attach,profileWeight S (q∘p) f a.1 := by rw [sum_attach]
    _ ≤ ∑ a ∈ U.attach,profileWeight S p f (lift a.1 a.2) :=
      sum_le_sum (fun a _ => hmono a.1 a.2)
    _ = ∑ b ∈ S',profileWeight S p f b := by
      dsimp [S']
      rw [sum_image]
      intro a ha b hb' h
      exact Subtype.ext (hi a.1 a.2 b.1 b.2 h)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub (fun b _ _ => profileWeight_nonneg S p f b)

end
end FranklV10PartitionCoarsen
#print axioms FranklV10PartitionCoarsen.partition_coarsen
