import Suite.FranklV10ShiftMarkers

namespace FranklV10ShiftMarkerProduct
open Finset FranklV10ShiftMarkers
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]

def markerLaw (b : I→ℝ) (δ : ℝ) (m : I→Bool×Bool) : ℝ :=
  ∏ i,markerWeight (b i) δ (m i)

theorem marker_law_normalized (b : I→ℝ) (δ : ℝ) : ∑ m : I→Bool×Bool,markerLaw b δ m=1 := by
  unfold markerLaw
  rw [← Fintype.prod_sum (fun i z => markerWeight (b i) δ z)]
  simp [marker_weight_total]

theorem marker_law_lower (b : I→ℝ) (δ : ℝ) (m : I→Bool×Bool)
    (hδ₀ : 0≤δ) (hδ : ∀ i,2*δ≤b i) (hb : ∀ i,2*b i≤1) :
    δ^(Fintype.card I)≤markerLaw b δ m := by
  unfold markerLaw
  have he : (∏ _ : I,δ)=δ^(Fintype.card I) := by simp
  rw [← he]
  apply prod_le_prod
  · intro _ _
    exact hδ₀
  · intro i _
    exact marker_weight_lower (hδ i) (hb i) (m i)

theorem independent_marker_site_mass (b : I→ℝ) (δ : ℝ) (i₀ : I) (m₀ : Bool×Bool) :
    (∑ m∈univ.filter (fun m : I→Bool×Bool => m i₀=m₀),markerLaw b δ m)=markerWeight (b i₀) δ m₀ := by
  let f : I→Bool×Bool→ℝ := fun i z =>
    if i=i₀ ∧ z≠m₀ then 0 else markerWeight (b i) δ z
  have hterm (m : I→Bool×Bool) :
      (if m i₀=m₀ then markerLaw b δ m else 0)=∏ i,f i (m i) := by
    by_cases h : m i₀=m₀
    · rw [if_pos h]
      unfold markerLaw
      apply prod_congr rfl
      intro i _
      by_cases hi : i=i₀
      · subst i
        simp [f,h]
      · simp [f,hi]
    · rw [if_neg h]
      symm
      apply prod_eq_zero (mem_univ i₀)
      simp [f,h]
  rw [sum_filter]
  simp_rw [hterm]
  rw [← Fintype.prod_sum f,prod_eq_single i₀]
  · unfold f
    simp only [true_and]
    rw [sum_eq_single m₀]
    · simp
    · intro z _ hz
      simp [hz]
    · simp
  · intro i _ h
    simp [f,h,marker_weight_total]
  · simp

def goodMarkers : Finset (I→Bool×Bool) :=
  univ.filter (fun m => ∀ i,m i≠(true,true))

/-- Actual independent marker law: good masks have probability
at least 1−(#sites)*δ by a proved finite union bound. -/
theorem marker_good_mass_lower (b : I→ℝ) (δ : ℝ) (hδ₀ : 0≤δ)
    (hδ : ∀ i,2*δ≤b i) (hb : ∀ i,2*b i≤1) :
    1-(Fintype.card I:ℝ)*δ≤∑ m∈goodMarkers,markerLaw b δ m := by
  classical
  have hnn (m : I→Bool×Bool) : 0≤markerLaw b δ m :=
    (pow_nonneg hδ₀ _).trans (marker_law_lower b δ m hδ₀ hδ hb)
  let Bad := (univ : Finset (I→Bool×Bool)).filter (fun m => ∃ i,m i=(true,true))
  have he (m : I→Bool×Bool) :
      (if ∃ i,m i=(true,true) then markerLaw b δ m else 0)≤
        ∑ i : I,if m i=(true,true) then markerLaw b δ m else 0 := by
    split_ifs with hm
    · obtain ⟨i,hi⟩ := hm
      have hh := single_le_sum (fun j (_ : j∈(univ : Finset I)) =>
        show 0 ≤ if m j=(true,true) then markerLaw b δ m else 0 by split <;> simp [hnn m]) (mem_univ i)
      simpa only [hi,if_true] using hh
    · exact sum_nonneg (fun j _ => by split <;> simp [hnn m])
  have hBad : (∑ m∈Bad,markerLaw b δ m)≤(Fintype.card I:ℝ)*δ := by
    have hh := sum_le_sum (fun m (_ : m∈(univ : Finset (I→Bool×Bool))) => he m)
    rw [sum_comm] at hh
    simp_rw [← sum_filter,independent_marker_site_mass,markerWeight] at hh
    simpa [Bad,nsmul_eq_mul] using hh
  have hpart : (∑ m∈goodMarkers,markerLaw b δ m)+(∑ m∈Bad,markerLaw b δ m)=1 := by
    unfold goodMarkers Bad
    simp_rw [sum_filter]
    rw [← sum_add_distrib,← marker_law_normalized b δ]
    apply sum_congr rfl
    intro m _
    by_cases hm : ∃ i,m i=(true,true)
    · obtain ⟨i,hi⟩ := hm
      have hn : ¬∀ j,m j≠(true,true) := fun h => h i hi
      rw [if_neg hn,if_pos ⟨i,hi⟩,zero_add]
    · have hn : ∀ j,m j≠(true,true) := fun j hj => hm ⟨j,hj⟩
      rw [if_pos hn,if_neg hm,add_zero]
  linarith only [hBad,hpart]

end
end FranklV10ShiftMarkerProduct
#print axioms FranklV10ShiftMarkerProduct.marker_law_normalized
#print axioms FranklV10ShiftMarkerProduct.marker_good_mass_lower
