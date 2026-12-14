import Suite.FranklV22YZB21PhysicalNormalization
namespace FranklV22YZB21SamePhysicalLaw
open Set Finset
open FranklV22YZB21PhysicalNormalization
open FranklV22YZLateB18CountInterface (avg)

noncomputable def tilt {I : Type*} (w x : I→ℝ) (m : ℝ) (i : {i // 0<x i}) :=
  w i*x i/m

theorem reconstruction_preserves_same_forecast_law {I : Type*} [Fintype I]
    (w x : I→ℝ) [DecidablePred (fun i=>0<x i)] {m : ℝ} (M : 0<m)
    (N : ∑ i,w i=1) (X : ∀ i,0≤x i) (f : ℝ→ℝ) :
    (∑ i,reconstruction (tilt w x m) (fun j=>x j.1) m i* f (rate (fun j=>x j.1) i))=
      ∑ i,w i*f (x i) := by
  have K : ∀ i : {i // 0<x i}, m*(tilt w x m i*(1/x i))=w i := by
    intro i
    unfold tilt
    field_simp [M.ne',i.2.ne'] <;> ring
  have K' : ∀ i : {i // 0<x i}, m*tilt w x m i/x i=w i := by
    intro i
    unfold tilt
    field_simp [M.ne',i.2.ne'] <;> ring
  rw [Fintype.sum_option]
  simp only [reconstruction,rate,avg,mul_sum,K,K']
  simp_rw [←Finset.subtype_univ (fun i : I=>0<x i),
    Finset.sum_subtype_eq_sum_filter]
  have D := sum_filter_add_sum_filter_not (s:=Finset.univ) (fun i=>0<x i) w
  rw [N] at D
  rw [show 1-(∑ i∈Finset.univ.filter (fun i=>0<x i),w i)=
    ∑ i∈Finset.univ.filter (fun i=>¬0<x i),w i by linarith only [D],Finset.sum_mul]
  have D' := sum_filter_add_sum_filter_not (s:=Finset.univ) (fun i=>0<x i) (fun i=>w i*f (x i))
  have H : (∑ i∈Finset.univ.filter (fun i=>¬0<x i),w i*f 0)=
      ∑ i∈Finset.univ.filter (fun i=>¬0<x i),w i*f (x i) := by
    refine sum_congr rfl fun i Hi=>?_
    have Z : x i=0 := le_antisymm (le_of_not_gt (mem_filter.mp Hi).2) (X i)
    rw [Z]
  rw [Finset.sum_subtype_eq_sum_filter (fun i=>w i*f (x i)),H,add_comm,D']

theorem actual_tilt_probability_and_reciprocal_cap {I : Type*} [Fintype I]
    (w x : I→ℝ) [DecidablePred (fun i=>0<x i)] {m : ℝ} (M : 0<m)
    (N : ∑ i,w i=1) (W : ∀ i,0≤w i) (X : ∀ i,0≤x i) (Mean : ∑ i,w i*x i=m) :
    (∀ i,0≤tilt w x m i) ∧
      (∑ i,tilt w x m i)=1 ∧
      m*avg (tilt w x m) (fun i=>1/x i.1)≤1 := by
  refine ⟨fun i=>div_nonneg (mul_nonneg (W i) i.2.le) M.le,?_,?_⟩
  · unfold tilt
    rw [←Finset.subtype_univ (fun i : I=>0<x i),
      Finset.sum_subtype_eq_sum_filter (fun i=>w i*x i/m)]
    rw [←Finset.sum_div]
    have D := sum_filter_add_sum_filter_not (s:=Finset.univ) (fun i=>0<x i) (fun i=>w i*x i)
    have H : ∑ i∈Finset.univ.filter (fun i=>¬0<x i),w i*x i=0 := by
      refine sum_eq_zero fun i Hi=>?_
      rw [le_antisymm (le_of_not_gt (mem_filter.mp Hi).2) (X i),mul_zero]
    rw [Mean,H,add_zero] at D
    rw [D,div_self M.ne']
  · simp only [avg,mul_sum]
    have H : ∀ i : {i // 0<x i},m*(tilt w x m i*(1/x i))=w i := by
      intro i; unfold tilt; field_simp [M.ne',i.2.ne'] <;> ring
    simp_rw [H,←Finset.subtype_univ (fun i : I=>0<x i),Finset.sum_subtype_eq_sum_filter w]
    rw [←N]
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun i _ _=>W i)

end FranklV22YZB21SamePhysicalLaw
#print axioms FranklV22YZB21SamePhysicalLaw.reconstruction_preserves_same_forecast_law
#print axioms FranklV22YZB21SamePhysicalLaw.actual_tilt_probability_and_reciprocal_cap
