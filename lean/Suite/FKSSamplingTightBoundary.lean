import Suite.FKSSamplingActualBasicCoordinateBits

namespace FKS
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 3000000
attribute [local instance] Classical.propDecidable
variable {I E : Type} [DecidableEq I] [Fintype I] [DecidableEq E] [Fintype E]

def samplingRowValue (A : I→E→ℚ) (x : E→ℚ) (i : I) : ℚ :=
  ∑ e,A i e*x e

def samplingTightRows (A : I→E→ℚ) (b : I→ℚ) (x : E→ℚ) : Finset I :=
  Finset.univ.filter (fun i=>samplingRowValue A x i=b i)

theorem sampling_row_value_step (A : I→E→ℚ) (x d : E→ℚ) (u : ℚ) (i : I) :
    samplingRowValue A (fun e=>x e+u*d e) i=samplingRowValue A x i+u*samplingRowValue A d i := by
  unfold samplingRowValue
  rw [Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun _ _=>by ring)

theorem sampling_tight_row_mem (A : I→E→ℚ) (b : I→ℚ) (x : E→ℚ) (i : I) :
    i∈samplingTightRows A b x ↔ samplingRowValue A x i=b i := by
  simp [samplingTightRows]

/-- First exact rational boundary along an admissible direction. Its
new row evaluates nontrivially on a direction annihilating the old
active rows, certifying genuine face reduction. -/
theorem sampling_tight_face_first_boundary (A : I→E→ℚ) (b : I→ℚ) (x d : E→ℚ)
    (hx : ∀ i,samplingRowValue A x i≤b i)
    (hd : ∀ i∈samplingTightRows A b x,samplingRowValue A d i=0)
    (hpos : ∃ i,0<samplingRowValue A d i) :
    ∃ (i : I) (u : ℚ),
      0<u ∧ 0<samplingRowValue A d i ∧
      u=(b i-samplingRowValue A x i)/samplingRowValue A d i ∧
      (∀ j,samplingRowValue A (fun e=>x e+u*d e) j≤b j) ∧
      samplingTightRows A b x ⊂ samplingTightRows A b (fun e=>x e+u*d e) ∧
      i∈samplingTightRows A b (fun e=>x e+u*d e) ∧
      i∉samplingTightRows A b x := by
  classical
  let C := Finset.univ.filter (fun i=>0<samplingRowValue A d i)
  let ratio (i : I) := (b i-samplingRowValue A x i)/samplingRowValue A d i
  have hC : C.Nonempty := by
    obtain ⟨i,hi⟩ := hpos
    exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
  obtain ⟨i,hi,hmin⟩ := Finset.exists_min_image C ratio hC
  let u := ratio i
  have hdi : 0<samplingRowValue A d i := (Finset.mem_filter.mp hi).2
  have hni : i∉samplingTightRows A b x := fun H=>hdi.ne' (hd _ H)
  have hsi : samplingRowValue A x i<b i := lt_of_le_of_ne (hx i)
    (fun H=>hni ((sampling_tight_row_mem A b x i).mpr H))
  have hu : 0<u := div_pos (sub_pos.mpr hsi) hdi
  have hFeas (j : I) : samplingRowValue A (fun e=>x e+u*d e) j≤b j := by
    rw [sampling_row_value_step]
    by_cases H : 0<samplingRowValue A d j
    · have HP : u≤ratio j := hmin j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,H⟩)
      have J := (le_div_iff₀ H).mp HP
      linarith only [J]
    · have HP := mul_nonpos_of_nonneg_of_nonpos hu.le (le_of_not_gt H)
      linarith only [HP,hx j]
  have hiNew : i∈samplingTightRows A b (fun e=>x e+u*d e) := by
    apply (sampling_tight_row_mem _ _ _ _).mpr
    rw [sampling_row_value_step]
    have J : u*samplingRowValue A d i=b i-samplingRowValue A x i :=
      div_mul_cancel₀ _ hdi.ne'
    linarith only [J]
  have hSub : samplingTightRows A b x⊆samplingTightRows A b (fun e=>x e+u*d e) := by
    intro j hj
    apply (sampling_tight_row_mem _ _ _ _).mpr
    rw [sampling_row_value_step,hd j hj,mul_zero,add_zero]
    exact (sampling_tight_row_mem _ _ _ _).mp hj
  exact ⟨i,u,hu,hdi,rfl,hFeas,Finset.ssubset_iff_subset_ne.mpr ⟨hSub,fun H=>hni (H.symm ▸ hiNew)⟩,hiNew,hni⟩

theorem sampling_tight_face_opposite_boundaries (A : I→E→ℚ) (b : I→ℚ) (x d : E→ℚ)
    (hx : ∀ i,samplingRowValue A x i≤b i)
    (hd : ∀ i∈samplingTightRows A b x,samplingRowValue A d i=0)
    (hpos : ∃ i,0<samplingRowValue A d i) (hneg : ∃ i,samplingRowValue A d i<0) :
    ∃ (u v : ℚ) (i j : I),
      0<u ∧ 0<v ∧
      u=(b i-samplingRowValue A x i)/samplingRowValue A d i ∧
      v=(b j-samplingRowValue A x j)/(-samplingRowValue A d j) ∧
      (∀ q,samplingRowValue A (fun e=>x e+u*d e) q≤b q) ∧
      (∀ q,samplingRowValue A (fun e=>x e-v*d e) q≤b q) ∧
      samplingTightRows A b x ⊂ samplingTightRows A b (fun e=>x e+u*d e) ∧
      samplingTightRows A b x ⊂ samplingTightRows A b (fun e=>x e-v*d e) ∧
      (∀ e,x e=(v/(u+v))*(x e+u*d e)+(u/(u+v))*(x e-v*d e)) := by
  classical
  let nd (e : E) := -d e
  have Hneg (i : I) : samplingRowValue A nd i= -samplingRowValue A d i := by
    unfold samplingRowValue nd
    simp only [mul_neg,Finset.sum_neg_distrib]
  obtain ⟨i,u,hu,_,hui,hF,hT,_,_⟩ := sampling_tight_face_first_boundary A b x d hx hd hpos
  obtain ⟨j,v,hv,_,hvj,hF',hT',_,_⟩ := sampling_tight_face_first_boundary A b x nd hx
    (fun i hi=>by rw [Hneg,hd i hi,neg_zero]) (by
      obtain ⟨i,hi⟩ := hneg
      exact ⟨i,by rw [Hneg]; linarith only [hi]⟩)
  have HE : (fun e=>x e+v*nd e)=(fun e=>x e-v*d e) := by funext e; simp [nd,sub_eq_add_neg]
  rw [Hneg] at hvj
  rw [HE] at hF' hT'
  refine ⟨u,v,i,j,hu,hv,hui,hvj,hF,hF',hT,hT',?_⟩
  intro e
  have H : u+v≠0 := (add_pos hu hv).ne'
  field_simp [H] <;> ring

#print axioms sampling_tight_face_first_boundary
#print axioms sampling_tight_face_opposite_boundaries
end
end FKS
