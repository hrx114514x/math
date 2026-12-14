import Suite.FranklV22ShiftVertexDimension

namespace FranklV22ShiftVertexPerturb
open Finset FranklV22ShiftVertexDimension
variable {J C : Type*} [Fintype J] [Fintype C]

theorem nonzero_null_on_support (coeff : C→J→ℝ) (p : J→ℝ)
    (h : Fintype.card C < (univ.filter (fun i => 0<p i)).card) :
    ∃ d : J→ℝ, d≠0 ∧ (∀ i, ¬0<p i → d i=0) ∧
       ∀ c,∑ i,d i*coeff c i=0 := by
  let S := {i : J // 0<p i}
  have hcard : Fintype.card C < Fintype.card S := by
    simpa only [S,Fintype.card_subtype] using h
  obtain ⟨e,he,hec⟩ := nonzero_null (fun c (i : S) => coeff c i) hcard
  let d : J→ℝ := fun i => if hi : 0<p i then e ⟨i,hi⟩ else 0
  refine ⟨d,?_,fun i hi => dif_neg hi,?_⟩
  · intro hzero
    apply he
    ext i
    have hh := congr_fun hzero i.val
    simpa only [d,dif_pos i.property,Pi.zero_apply] using hh
  intro c
  calc
    _ = ∑ i∈univ.filter (fun i => 0<p i),d i*coeff c i := by
      symm
      apply sum_subset (filter_subset _ _)
      intro i _ hi
      have hni : ¬0<p i := by simpa using hi
      simp only [d,dif_neg hni,zero_mul]
    _ = ∑ i : S,e i*coeff c i := by
      rw [Finset.sum_subtype (p:=fun i => 0<p i) _ (fun i => by simp)]
      apply sum_congr rfl
      intro i _
      simp only [d,dif_pos i.property]
    _ = 0 := hec c

theorem small_perturbation (p d : J→ℝ) (hp : ∀ i,0≤p i)
    (hd : ∀ i, ¬0<p i → d i=0) (he : d≠0) :
    ∃ t : ℝ,0<t ∧ ∀ i, t*|d i|≤p i := by
  let S := univ.filter (fun i => 0<p i)
  have hS : S.Nonempty := by
    by_contra hh
    apply he
    ext i
    change d i=0
    apply hd
    intro hp'
    exact hh ⟨i,mem_filter.mpr ⟨mem_univ _,hp'⟩⟩
  let f := fun i => p i/(1+|d i|)
  obtain ⟨i,hi,hmin⟩ := S.exists_min_image f hS
  have hi' := (mem_filter.mp hi).2
  refine ⟨f i,div_pos hi' (by positivity),?_⟩
  intro j
  by_cases h : 0<p j
  · have hh := hmin j (mem_filter.mpr ⟨mem_univ _,h⟩)
    change f i≤p j/(1+|d j|) at hh
    have hbound := (le_div_iff₀ (show 0<1+|d j| by positivity)).mp hh
    linarith only [hbound,show 0≤f i from div_nonneg hi'.le (by positivity)]
  · simpa only [hd j h,abs_zero,mul_zero] using hp j

end FranklV22ShiftVertexPerturb
#print axioms FranklV22ShiftVertexPerturb.nonzero_null_on_support
#print axioms FranklV22ShiftVertexPerturb.small_perturbation
