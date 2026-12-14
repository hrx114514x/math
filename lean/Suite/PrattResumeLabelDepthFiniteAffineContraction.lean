import Suite.PrattResumeLabelDepthSmoothLawDistance
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
namespace Pratt
open Filter MeasureTheory Set Topology
open scoped Classical BigOperators
noncomputable section
set_option maxHeartbeats 2400000

theorem pratt_label_weighted_mark_test_integrable {n : ℕ}
    (ρ : Fin n→Measure ℝ) [∀ i,IsProbabilityMeasure (ρ i)]
    (F : PrattBoundedSmoothTest) (s : ℝ) (w : Fin n→ℝ) :
    Integrable (fun z : Fin n→ℝ=>F.f (s+∑ i,w i*z i)) (Measure.pi ρ) := by
  obtain ⟨C,hC⟩:=F.bound
  refine (integrable_const C).mono' ?_ (Eventually.of_forall (fun z=>by
    simpa only [Real.norm_eq_abs] using hC (s+∑ i,w i*z i)))
  exact (F.cont.comp (continuous_const.add (continuous_finset_sum _ (fun i _=>
    continuous_const.mul (continuous_apply i))))).measurable.aestronglyMeasurable

theorem pratt_label_weighted_mark_test_split {n : ℕ}
    (ρ : Fin (n+1)→Measure ℝ) [∀ i,IsProbabilityMeasure (ρ i)]
    (F : PrattBoundedSmoothTest) (s : ℝ) (w : Fin (n+1)→ℝ) :
    let P := (ρ 0).prod (Measure.pi (fun i : Fin n=>ρ i.succ))
    let G (z : ℝ×(Fin n→ℝ)) := F.f ((s+∑ i : Fin n,w i.succ*z.2 i)+w 0*z.1)
    Integrable G P ∧ (∫ z,F.f (s+∑ i,w i*z i) ∂Measure.pi ρ)=∫ z,G z ∂P := by
  dsimp only
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1)=>ℝ) 0).symm
  have hm := (measurePreserving_piFinSuccAbove ρ 0).symm
  let A (z : Fin (n+1)→ℝ) := F.f (s+∑ i,w i*z i)
  let G (z : ℝ×(Fin n→ℝ)) := F.f ((s+∑ i : Fin n,w i.succ*z.2 i)+w 0*z.1)
  let P := (ρ 0).prod (Measure.pi (fun i : Fin n=>ρ i.succ))
  have hE : A∘e=G := by
    funext z
    have he : e z=Fin.cons z.1 z.2 := by simp [e,MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNth_zero,Fin.consEquiv]
    simp only [Function.comp_apply,A,G,he,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ]
    congr 1
    ring
  have hi := pratt_label_weighted_mark_test_integrable ρ F s w
  have hR : MeasurePreserving e P (Measure.pi ρ) := by simpa only [P,Fin.zero_succAbove] using hm
  have hI := (hR.integrable_comp_emb e.measurableEmbedding).mpr hi
  rw [hE] at hI
  have hS := hR.integral_comp' (f:=e) A
  change (∫ z,(A∘e) z ∂P)=(∫ z,A z ∂Measure.pi ρ) at hS
  rw [hE] at hS
  exact ⟨hI,hS.symm⟩

theorem pratt_label_finite_affine_conditionals_compare (n : ℕ)
    (ρ σ : Fin n→Measure ℝ) [∀ i,IsProbabilityMeasure (ρ i)] [∀ i,IsProbabilityMeasure (σ i)]
    (F : PrattBoundedSmoothTest) (s D : ℝ) (w : Fin n→ℝ) (hW : ∀ i,0≤w i)
    (hD : ∀ i (b a : ℝ),0≤a →
      |(∫ y,F.f (b+a*y) ∂ρ i)-(∫ y,F.f (b+a*y) ∂σ i)|≤a^2*D) :
    |(∫ z,F.f (s+∑ i,w i*z i) ∂Measure.pi ρ)-
      (∫ z,F.f (s+∑ i,w i*z i) ∂Measure.pi σ)|≤D*(∑ i,w i^2) := by
  induction n generalizing s with
  | zero =>
    simp [Measure.pi_of_empty]
  | succ n ih =>
    let τ (i : Fin (n+1)) : Measure ℝ := Fin.cases (motive:=fun _=>Measure ℝ) (σ 0) (fun j=>ρ j.succ) i
    letI (i : Fin (n+1)) : IsProbabilityMeasure (τ i) := by
      refine Fin.cases (motive:=fun i=>IsProbabilityMeasure (τ i)) ?_ (fun j=>?_) i
      · exact inferInstanceAs (IsProbabilityMeasure (σ 0))
      · exact inferInstanceAs (IsProbabilityMeasure (ρ j.succ))
    let T (θ : Fin (n+1)→Measure ℝ) := ∫ z,F.f (s+∑ i,w i*z i) ∂Measure.pi θ
    let P := Measure.pi (fun i : Fin n=>ρ i.succ)
    let Q := Measure.pi (fun i : Fin n=>σ i.succ)
    let A (z : ℝ×(Fin n→ℝ)) := F.f ((s+∑ i : Fin n,w i.succ*z.2 i)+w 0*z.1)
    have hA := pratt_label_weighted_mark_test_split ρ F s w
    have hB := pratt_label_weighted_mark_test_split τ F s w
    have hC := pratt_label_weighted_mark_test_split σ F s w
    have hτtail : (fun j : Fin n=>τ j.succ)=(fun j=>ρ j.succ) := by funext j; simp [τ]
    have hτhead : τ 0=σ 0 := rfl
    simp only [hτtail,hτhead] at hB
    have h1 : |T ρ-T τ|≤(w 0)^2*D := by
      change |(∫ z,F.f (s+∑ i,w i*z i) ∂Measure.pi ρ)-
        (∫ z,F.f (s+∑ i,w i*z i) ∂Measure.pi τ)|≤_
      rw [hA.2,hB.2,integral_prod_symm _ hA.1,integral_prod_symm _ hB.1]
      rw [←integral_sub hA.1.integral_prod_right hB.1.integral_prod_right,←Real.norm_eq_abs]
      refine (norm_integral_le_integral_norm _).trans ?_
      have hp (z : Fin n→ℝ) : |(∫ y,A (y,z) ∂ρ 0)-(∫ y,A (y,z) ∂σ 0)|≤(w 0)^2*D :=
        hD 0 (s+∑ i : Fin n,w i.succ*z i) (w 0) (hW 0)
      exact (integral_mono (hA.1.integral_prod_right.sub hB.1.integral_prod_right).norm
        (integrable_const _) (fun z=>by rw [Real.norm_eq_abs]; exact hp z)).trans_eq (by simp [Measure.real])
    have h2 : |T τ-T σ|≤D*(∑ i : Fin n,w i.succ^2) := by
      change |(∫ z,F.f (s+∑ i,w i*z i) ∂Measure.pi τ)-
        (∫ z,F.f (s+∑ i,w i*z i) ∂Measure.pi σ)|≤_
      rw [hB.2,hC.2,integral_prod _ hB.1,integral_prod _ hC.1]
      rw [←integral_sub hB.1.integral_prod_left hC.1.integral_prod_left,←Real.norm_eq_abs]
      refine (norm_integral_le_integral_norm _).trans ?_
      have hp (y : ℝ) : |(∫ z,A (y,z) ∂P)-(∫ z,A (y,z) ∂Q)|≤D*(∑ i : Fin n,w i.succ^2) := by
        have H := ih (fun i=>ρ i.succ) (fun i=>σ i.succ) (s+w 0*y)
          (fun i=>w i.succ) (fun i=>hW i.succ) (fun i=>hD i.succ)
        simpa only [A,show ∀ (x y z : ℝ),x+y+z=x+z+y by intros; ring] using H
      exact (integral_mono (hB.1.integral_prod_left.sub hC.1.integral_prod_left).norm
        (integrable_const _) (fun z=>by rw [Real.norm_eq_abs]; exact hp z)).trans_eq (by simp [Measure.real])
    change |T ρ-T σ|≤_
    exact ((abs_sub_le _ (T τ) _).trans (add_le_add h1 h2)).trans_eq
      (by rw [Fin.sum_univ_succ]; ring)

#print axioms pratt_label_finite_affine_conditionals_compare
end
end Pratt
