import Suite.PrattResumeLabelDepthAtomicProducts
import Suite.PrattResumeLabelDepthMarkedSubsequences
import Suite.PrattResumeLabelDepthOrderedSamplingWeight
namespace Pratt
open Filter MeasureTheory Set Topology
open scoped Classical ENNReal BigOperators
noncomputable section
set_option maxHeartbeats 1800000

abbrev PrattMarkSpace := Icc (0:ℝ) 1 × ℝ

def prattLabelMarkedInteriorTest (k : ℕ) (δ : ℝ) (W : (Fin k→PrattMarkSpace)→ℝ)
    (x : Fin k→PrattMarkSpace) : ℝ :=
  if (∀ i,δ≤(x i).1.val) ∧ (∑ i,(x i).1.val)≤1-δ then
    W x*(∏ i,(1 - (∑ j ∈ Finset.univ.filter (fun j : Fin k => j < i), (x j).1.val))⁻¹)
  else 0

/-- Product atomic expectation with the literal finite conditional
sampling density. The sole scalar is the explicit finite JL mass. -/
theorem pratt_label_depth_sampling_model_measure (B : ℕ→ℝ) (u δ : ℝ) (k : ℕ)
    (hu : 0<u) (W : (Fin k→PrattMarkSpace)→ℝ)
    (hA : 0<∑ q∈prattLabelExpPrimeCut u,prattLabelMarkedLawWeight q) :
    let Q := prattLabelExpPrimeCut u
    let muU := (prattLabelNormalizedMarkedLaw B u : Measure PrattMarkSpace)
    let W' (f : PrattPrimeTuple Q k) := W (fun i=>(prattLabelMarkedLawPosition u (f i).val,B (f i).val))
    (∑ f : PrattPrimeTuple Q k,prattLabelTupleCutWeight δ u W' f/((∏ i,((f i).val-1:ℕ):ℕ):ℝ))=
      ((∑ q∈Q,prattLabelMarkedLawWeight q)/u)^k*
        (∫ x,prattLabelMarkedInteriorTest k δ W x ∂(Measure.pi (fun _ : Fin k=>muU))) := by
  dsimp only
  let Q := prattLabelExpPrimeCut u
  let Z := ∑ q∈Q,prattLabelMarkedLawWeight q
  let w (q : {q : ℕ // q∈Q}) := prattLabelMarkedLawWeight q.val/Z
  let x (q : {q : ℕ // q∈Q}) : PrattMarkSpace := (prattLabelMarkedLawPosition u q.val,B q.val)
  have hZ : 0<Z := hA
  have hW (q) : 0≤w q := div_nonneg (pratt_label_marked_law_weight_nonneg u _ q.property) hZ.le
  have hMu : (prattLabelNormalizedMarkedLaw B u : Measure PrattMarkSpace)=
      prattLabelFiniteAtomicMeasure Finset.univ w x := by
    rw [prattLabelNormalizedMarkedLaw,dif_pos hA]
    change prattLabelFiniteAtomicMeasure Q (fun q=>prattLabelMarkedLawWeight q/Z)
      (fun q=>(prattLabelMarkedLawPosition u q,B q))=_
    unfold prattLabelFiniteAtomicMeasure
    rw [Finset.univ_eq_attach, Finset.sum_attach Q (fun q : ℕ => ENNReal.ofReal (prattLabelMarkedLawWeight q/Z) • Measure.dirac (prattLabelMarkedLawPosition u q,B q))]
  simp_rw [hMu,pratt_label_atomic_product_integral w x hW,Finset.mul_sum]
  refine Finset.sum_congr (by ext f; simp) ?_
  intro f _
  let W' := fun f : PrattPrimeTuple Q k=>W (fun i=>x (f i))
  have hpos (i : Fin k) :
      ((x (f i)).1:ℝ)=prattLabelTupleMass u f i :=
    pratt_label_marked_law_position_exact u hu (f i).property
  have hq (i : Fin k) : (f i).val.Prime := (Finset.mem_filter.mp (f i).property).2
  change prattLabelTupleCutWeight δ u W' f/((∏ i,((f i).val-1:ℕ):ℕ):ℝ)=
    (Z/u)^k*((∏ i,w (f i))*prattLabelMarkedInteriorTest k δ W (fun i=>x (f i)))
  unfold prattLabelTupleCutWeight prattLabelMarkedInteriorTest
  simp_rw [hpos]
  split_ifs with h
  · rw [Nat.cast_prod]
    have hPiece (i : Fin k) :
        prattLabelTupleMass u f i/((↑((f i).val-1:ℕ)):ℝ)=(Z/u)*w (f i) := by
      rw [Nat.cast_sub (hq i).one_lt.le,Nat.cast_one]
      unfold w prattLabelTupleMass prattLabelChildMass prattLabelMarkedLawWeight
      have hqR : (1 : ℝ) < ((f i).val : ℝ) := by exact_mod_cast (hq i).one_lt
      field_simp [hu.ne',hZ.ne', (sub_pos.mpr hqR).ne'] <;> ring
    let d (i : Fin k) := (1 - (∑ j ∈ Finset.univ.filter (fun j : Fin k => j < i), prattLabelTupleMass u f j))⁻¹
    change ((∏ i,prattLabelTupleMass u f i*d i)*W' f)/∏ i,((↑((f i).val-1:ℕ)):ℝ)=
      (Z/u)^k*((∏ i,w (f i))*(W' f*(∏ i,d i)))
    rw [mul_div_right_comm,←Finset.prod_div_distrib]
    simp_rw [show ∀ a b c : ℝ,a*b/c=a/c*b by intros; ring,hPiece,Finset.prod_mul_distrib]
    simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
    ring
  · simp

#print axioms pratt_label_depth_sampling_model_measure
end
end Pratt
