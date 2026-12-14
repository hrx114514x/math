import Suite.FranklV10MaskedCoarsen

namespace FranklV10MaskedCoarsenTower
open Finset FranklV10MaskedCoarsen
noncomputable section
variable {W A B : Type*}

theorem mass_nonneg [DecidableEq A] (S : Finset W) (p : W→ℝ) (f : W→A) (a : A)
    (hp : ∀ w∈S,0≤p w) : 0≤fiberMass S p f a :=
  sum_nonneg (fun w hw => hp w (mem_filter.mp hw).1)

theorem mass_mono [DecidableEq A] (S T : Finset W) (p : W→ℝ) (f : W→A) (a : A)
    (hp : ∀ w∈T,0≤p w) (hST : S⊆T) : fiberMass S p f a≤fiberMass T p f a := by
  unfold fiberMass
  apply sum_le_sum_of_subset_of_nonneg
  · intro w hw
    obtain ⟨hw,he⟩ := mem_filter.mp hw
    exact mem_filter.mpr ⟨hST hw,he⟩
  · intro w hw _
    exact hp w (mem_filter.mp hw).1

/-- Actual tower law for a coarsened observation, with a genuine finite
probability law. This is stronger than a tower identity postulated on
a list of already normalized cell masses. -/
theorem coarse_success_from_fine [DecidableEq A] [DecidableEq B] [Fintype B]
    (S : Finset W) (p : W→ℝ) (g : W→B) (c : B→A) (bit : W→Bool) (a : A)
    (hp : ∀ w∈S,0≤p w) :
    (∑ w∈S.filter (fun w => c (g w)=a),p w*
      (fiberMass (S.filter (fun w => bit w=true)) p g (g w)/fiberMass S p g (g w))) =
      fiberMass (S.filter (fun w => bit w=true)) p (c ∘ g) a := by
  let T := S.filter (fun w => c (g w)=a)
  let U : Finset B := univ.filter (fun j => c j=a)
  let m := fiberMass S p g
  let q := fiberMass (S.filter (fun w => bit w=true)) p g
  have hm : T.toSet.MapsTo g U := by
    intro w hw
    simpa [U] using (mem_filter.mp (show w∈T from hw)).2
  have he := Finset.sum_fiberwise_of_maps_to hm (fun w => p w*(q (g w)/m (g w)))
  rw [fiber_coarsen]
  change (∑ w∈T,p w*(q (g w)/m (g w))) = ∑ j∈U,q j
  rw [← he]
  apply sum_congr rfl
  intro j hj
  have hc := (mem_filter.mp (show j∈univ.filter (fun j : B => c j=a) from hj)).2
  have hfilter : T.filter (fun w => g w=j)=S.filter (fun w => g w=j) := by
    ext w
    simp only [T,mem_filter]
    constructor
    · tauto
    · rintro ⟨hw,heq⟩
      exact ⟨⟨hw,by simp [heq,hc]⟩,heq⟩
  have hconst : (∑ w∈T.filter (fun w => g w=j),p w*(q (g w)/m (g w))) =
      ∑ w∈T.filter (fun w => g w=j),p w*(q j/m j) :=
    sum_congr rfl (fun w hw => by rw [(mem_filter.mp hw).2])
  rw [hconst,hfilter,← sum_mul]
  change m j*(q j/m j)=q j
  by_cases hz : m j=0
  · have hq₀ : 0≤q j := mass_nonneg _ _ _ _ (fun w hw => hp w (mem_filter.mp hw).1)
    have hqm : q j≤m j := mass_mono _ _ _ _ _ hp (filter_subset _ _)
    have heq : q j=0 := le_antisymm (hqm.trans (le_of_eq hz)) hq₀
    simp [hz,heq]
  · field_simp

end
end FranklV10MaskedCoarsenTower
#print axioms FranklV10MaskedCoarsenTower.coarse_success_from_fine
