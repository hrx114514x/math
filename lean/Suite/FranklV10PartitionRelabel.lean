import Suite.FranklV10WeightedField

namespace FranklV10PartitionRelabel
open Finset Real FranklV10WeightedField
open scoped Classical
noncomputable section
variable {X P Q : Type*} [DecidableEq X] [DecidableEq P] [DecidableEq Q]

/-- A weighted max-over-fiber partition depends only on the equivalence
relation induced by the profiles on surviving inputs. Duplicate query
labels and clipping therefore do not change this partition. -/
theorem partition_relabel (S : Finset X) (profile₁ : X→P) (profile₂ : X→Q)
    (f : X→ℝ) (he : ∀ x∈S,∀ y∈S,profile₁ x=profile₁ y ↔ profile₂ x=profile₂ y) :
    partition S profile₁ f = partition S profile₂ f := by
  let choose (p : P) (hp : p∈S.image profile₁) : X := (mem_image.mp hp).choose
  have hx (p : P) (hp : p∈S.image profile₁) :
      choose p hp ∈ S ∧ profile₁ (choose p hp)=p := (mem_image.mp hp).choose_spec
  unfold partition
  apply sum_bij (fun p hp => profile₂ (choose p hp))
  · intro p hp
    exact mem_image_of_mem _ (hx p hp).1
  · intro p hp q hq heq
    have hh := (he _ (hx p hp).1 _ (hx q hq).1).mpr heq
    simpa only [(hx p hp).2,(hx q hq).2] using hh
  · intro q hq
    obtain ⟨y,hy,hyq⟩ := mem_image.mp hq
    let p := profile₁ y
    have hp : p∈S.image profile₁ := mem_image_of_mem _ hy
    refine ⟨p,hp,?_⟩
    exact ((he _ (hx p hp).1 _ hy).mp (hx p hp).2).trans hyq
  · intro p hp
    let y := choose p hp
    have hy := hx p hp
    have hf : S.filter (fun x => profile₁ x=p) = S.filter (fun x => profile₂ x=profile₂ y) := by
      ext x
      by_cases hh : x∈S
      · simp only [mem_filter,hh,true_and]
        rw [← hy.2]
        exact he x hh y hy.1
      · simp [hh]
    change profileWeight S profile₁ f p = profileWeight S profile₂ f (profile₂ y)
    unfold profileWeight
    rw [hf]

end
end FranklV10PartitionRelabel
#print axioms FranklV10PartitionRelabel.partition_relabel
