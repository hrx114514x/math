import Suite.FranklV10MaskedTelescoping

namespace FranklV10MaskedCoarsen
open Finset FranklV10MaskedConstants FranklV10MaskedCondition
noncomputable section
variable {W A B : Type*}

def fiberMass [DecidableEq A] (S : Finset W) (p : W→ℝ) (f : W→A) (a : A) :=
  ∑ w∈S.filter (fun w => f w=a),p w

theorem fiber_coarsen [DecidableEq A] [DecidableEq B] [Fintype B]
    (S : Finset W) (p : W→ℝ) (g : W→B) (c : B→A) (a : A) :
    fiberMass S p (c ∘ g) a = ∑ b∈univ.filter (fun b => c b=a),fiberMass S p g b := by
  unfold fiberMass
  let T := S.filter (fun w => (c ∘ g) w=a)
  let U : Finset B := univ.filter (fun b => c b=a)
  have hm : T.toSet.MapsTo g U := by
    intro w hw
    simpa [T,U] using (mem_filter.mp (show w∈T from hw)).2
  have he := Finset.sum_fiberwise_of_maps_to hm p
  change (∑ w∈T,p w) = ∑ b∈U,∑ w∈S.filter (fun w => g w=b),p w
  rw [← he]
  apply sum_congr rfl
  intro b hb
  have hc := (mem_filter.mp (show b∈univ.filter (fun b : B => c b=a) from hb)).2
  congr 1
  ext w
  simp only [T,mem_filter,Function.comp_apply]
  constructor
  · tauto
  · rintro ⟨hw,heq⟩
    exact ⟨⟨hw,by simpa only [heq] using hc⟩,heq⟩

/-- Actual binary conditional entropy computed from true finite event
masses. The bit law and the observation map are arbitrary. -/
def conditionalEntropy [DecidableEq A] [Fintype A] (S : Finset W) (p : W→ℝ)
    (bit : W→Bool) (f : W→A) : ℝ :=
  ∑ a : A, fiberMass S p f a*bitEntropy
    (fiberMass (S.filter (fun w => bit w=true)) p f a/fiberMass S p f a)

theorem conditional_entropy_coarsen [DecidableEq A] [DecidableEq B] [Fintype A] [Fintype B]
    (S : Finset W) (p : W→ℝ) (hp : ∀ w∈S,0≤p w) (bit : W→Bool) (g : W→B) (c : B→A) :
    conditionalEntropy S p bit g≤conditionalEntropy S p bit (c ∘ g) := by
  unfold conditionalEntropy
  let T := S.filter (fun w => bit w=true)
  let m := fiberMass S p g
  let q := fiberMass T p g
  let V := fun (b : B) => m b*bitEntropy (q b/m b)
  have hV := Finset.sum_fiberwise_of_maps_to (show (univ : Finset B).toSet.MapsTo c (univ : Finset A) by simp) V
  change (∑ b : B,V b)≤_
  rw [←hV]
  apply sum_le_sum
  intro a ha
  rw [fiber_coarsen S p g c a,fiber_coarsen T p g c a]
  apply entropy_refining_binary _ m q
  · intro b hb
    unfold m fiberMass
    exact sum_nonneg (fun w hw => hp w (mem_filter.mp hw).1)
  · intro b hb
    unfold q fiberMass
    exact sum_nonneg (fun w hw => hp w (mem_filter.mp (mem_filter.mp hw).1).1)
  · intro b hb
    unfold m q fiberMass
    apply sum_le_sum_of_subset_of_nonneg
    · intro w hw
      obtain ⟨hw,hg⟩ := mem_filter.mp hw
      exact mem_filter.mpr ⟨(mem_filter.mp hw).1,hg⟩
    · intro w hw _
      exact hp w (mem_filter.mp hw).1

end
end FranklV10MaskedCoarsen
#print axioms FranklV10MaskedCoarsen.conditional_entropy_coarsen
