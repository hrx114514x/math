import Suite.PrattResumeLabelDepthSampleAverageTruncation
import Suite.PrattResumeLabelDepthActualSoftTests
import Suite.PrattResumeLabelDepthMarkedRootError
import Suite.PrattResumeLabelDepthSmallChildFiniteTail
import Suite.PrattResumeLabelDepthSmallEntropyActual
namespace Pratt
open Filter MeasureTheory Set Topology
open scoped Classical BoundedContinuousFunction BigOperators
noncomputable section
set_option maxHeartbeats 2600000

def prattLabelActualDistinctSamples (u : ℝ) (k p : ℕ) :
    Finset (PrattPrimeTuple (prattLabelExpPrimeCut u) k) :=
  (prattPrimeTupleDistinct (prattLabelExpPrimeCut u) k).filter (fun f=>∀ i,(f i).val∈children p)

def prattLabelActualSampleFullMean (B : ℕ→ℝ) (k : ℕ) (u : ℝ) (F : ℝ→ℝ) : ℝ :=
  let Q := prattLabelExpPrimeCut u
  (∑ p∈Q,∑ f∈prattLabelActualDistinctSamples u k p,
    prattLabelTupleSamplingWeight u f*
      F (1+∑ i,prattLabelTupleMass u f i*(B (f i).val+Real.log (prattLabelTupleMass u f i))))/(Q.card:ℝ)

def prattLabelActualSampleMass (k : ℕ) (u : ℝ) : ℝ :=
  let Q := prattLabelExpPrimeCut u
  (∑ p∈Q,∑ f∈prattLabelActualDistinctSamples u k p,prattLabelTupleSamplingWeight u f)/(Q.card:ℝ)

def prattLabelActualSampleResidual (k : ℕ) (u : ℝ) : ℝ :=
  let Q := prattLabelExpPrimeCut u
  (∑ p∈Q,∑ f∈prattLabelActualDistinctSamples u k p,prattLabelTupleSamplingWeight u f *
    (1-∑ i,prattLabelTupleMass u f i))/(Q.card:ℝ)

def prattLabelActualSampleChildImage {Q : Finset ℕ} {k : ℕ} (f : PrattPrimeTuple Q k) : Finset ℕ :=
  Finset.univ.image (fun i=> (f i).val)

theorem pratt_label_actual_sample_weight_sum_image
    {Q : Finset ℕ} {k : ℕ} (f : PrattPrimeTuple Q k) (hf : f∈prattPrimeTupleDistinct Q k)
    (g : ℕ→ℝ) :
    (∑ q∈prattLabelActualSampleChildImage f,g q)=∑ i,g (f i).val := by
  unfold prattLabelActualSampleChildImage
  apply Finset.sum_image
  intro i hi j hj he
  exact (Finset.mem_filter.mp hf).2 (Subtype.ext he)

theorem pratt_label_actual_childmass_nonneg (u : ℝ) (hu : 0<u) (q : ℕ) (hq : q.Prime) :
    0≤prattLabelChildMass u q :=
  div_nonneg (Real.log_nonneg (by exact_mod_cast hq.one_lt.le)) hu.le

/-- Literal sample recursions versus the full root recursion once the
true without-replacement row probabilities are subprobabilities. -/
theorem pratt_label_actual_sample_root_truncation
    (B : ℕ→ℝ) (k : ℕ) (u : ℝ) (hu : 0<u) (δ : ℝ) (hδ : 0<δ)
    (F : PrattBoundedSmoothTest) (C : ℝ) (hC : ∀ x,|F.f x|≤C)
    (hN : 0<(prattLabelExpPrimeCut u).card)
    (hn : ∀ p∈prattLabelExpPrimeCut u,∀ f∈prattLabelActualDistinctSamples u k p,
      0≤prattLabelTupleSamplingWeight u f)
    (hψ : ∀ p∈prattLabelExpPrimeCut u,
      (∑ f∈prattLabelActualDistinctSamples u k p,prattLabelTupleSamplingWeight u f)≤1)
    (hW : ∀ p∈prattLabelExpPrimeCut u,(∑ q∈children p,prattLabelChildMass u q)≤1) :
    let d (p : ℕ) := |B p-(1+(∑ q∈children p,prattLabelChildMass u q*B q)+
      (∑ q∈children p,prattLabelChildMass u q*Real.log (prattLabelChildMass u q)))|
    let r (p : ℕ) := ∑ q∈(children p).filter (fun q=>prattLabelChildMass u q≤δ),
      prattLabelChildMass u q*(|B q|+|Real.log (prattLabelChildMass u q)|)
    |prattLabelDepthAvg u (fun p=>F.f (B p))-prattLabelActualSampleFullMean B k u F.f|≤
      (2*C+1)*(prattLabelDepthAvg u d+prattLabelDepthAvg u r)+C*(1-prattLabelActualSampleMass k u)+
        (2*C/δ)*prattLabelActualSampleResidual k u := by
  dsimp only
  let P := prattLabelExpPrimeCut u
  let T := prattLabelActualDistinctSamples u k
  let R := fun (_ : ℕ) (f : PrattPrimeTuple P k)=>prattLabelActualSampleChildImage f
  let p (a : ℕ) (f : PrattPrimeTuple P k) := prattLabelTupleSamplingWeight u f
  let w := prattLabelChildMass u
  let g (q : ℕ) := B q+Real.log (w q)
  have hR (a) (_ : a∈P) (f) (hf : f∈T a) : R a f⊆children a := by
    intro q hq
    obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp hq
    exact (Finset.mem_filter.mp hf).2 i
  have hSub (a) (_ : a∈P) (f) (hf : f∈T a) :
      f∈prattPrimeTupleDistinct P k := (Finset.mem_filter.mp hf).1
  have hN' : (0:ℝ)<P.card := by exact_mod_cast hN
  have hg (q : ℕ) : |g q|≤|B q|+|Real.log (w q)| := abs_add_le _ _
  have h := pratt_label_sample_root_truncation P children T R p B w g hR hn hψ
    (fun a _ q hq=>pratt_label_actual_childmass_nonneg u hu q (child_prime hq)) hW δ hδ F C hC
  have hC₀ : 0≤C := (abs_nonneg _).trans (hC 0)
  have hRw (a : ℕ) (f : PrattPrimeTuple P k) (hf : f∈T a) (η : ℕ→ℝ) :
      (∑ q∈R a f,η q)=∑ i,η (f i).val :=
    pratt_label_actual_sample_weight_sum_image f (Finset.mem_filter.mp hf).1 η
  have hL (a : ℕ) (f : PrattPrimeTuple P k) (hf : f∈T a) :
      (1+∑ q∈R a f,w q*g q)=
        1+∑ i,prattLabelTupleMass u f i*(B (f i).val+Real.log (prattLabelTupleMass u f i)) :=
    congrArg (1+·) (hRw a f hf (fun q=>w q*g q))
  have hRes (a : ℕ) (f : PrattPrimeTuple P k) (hf : f∈T a) :
      (1-∑ q∈R a f,w q)=1-∑ i,prattLabelTupleMass u f i :=
    congrArg (1-·) (hRw a f hf w)
  have hF (a : ℕ) : (1+∑ q∈children a,w q*g q)=1+(∑ q∈children a,w q*B q)+
      (∑ q∈children a,w q*Real.log (w q)) := by simp_rw [g,mul_add,Finset.sum_add_distrib]; ring
  have hS (a : ℕ) :
      (∑ q∈(children a).filter (fun q=>w q≤δ),w q*|g q|)≤
        ∑ q∈(children a).filter (fun q=>w q≤δ),w q*(|B q|+|Real.log (w q)|) :=
    Finset.sum_le_sum (fun q hq=>mul_le_mul_of_nonneg_left (hg q)
      (pratt_label_actual_childmass_nonneg u hu q (child_prime (Finset.mem_filter.mp hq).1)))
  have hLe : |(∑ a∈P,F.f (B a))-(∑ a∈P,∑ f∈T a,p a f*F.f
      (1+∑ i,prattLabelTupleMass u f i*(B (f i).val+Real.log (prattLabelTupleMass u f i))))|≤
      (2*C+1)*(∑ a∈P,(|B a-(1+(∑ q∈children a,w q*B q)+(∑ q∈children a,w q*Real.log (w q)))|+
        ∑ q∈(children a).filter (fun q=>w q≤δ),w q*(|B q|+|Real.log (w q)|)))+
      C*(∑ a∈P,(1-∑ f∈T a,p a f))+
      (2*C/δ)*(∑ a∈P,∑ f∈T a,p a f*(1-∑ i,prattLabelTupleMass u f i)) := by
    dsimp only at h
    have he₁ : (∑ a∈P,∑ f∈T a,p a f*F.f (1+∑ q∈R a f,w q*g q))=
        ∑ a∈P,∑ f∈T a,p a f*F.f
          (1+∑ i,prattLabelTupleMass u f i*(B (f i).val+Real.log (prattLabelTupleMass u f i))) :=
      Finset.sum_congr rfl (fun a _=>Finset.sum_congr rfl (fun f hf=>by rw [hL a f hf]))
    have he₂ : (∑ a∈P,∑ f∈T a,p a f*(1-∑ q∈R a f,w q))=
        ∑ a∈P,∑ f∈T a,p a f*(1-∑ i,prattLabelTupleMass u f i) :=
      Finset.sum_congr rfl (fun a _=>Finset.sum_congr rfl (fun f hf=>by rw [hRes a f hf]))
    simp_rw [he₁,he₂,hF] at h
    refine h.trans (add_le_add_right (add_le_add_right ?_ _) _)
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun a _=>add_le_add_left (hS a) _)) (by positivity)
  unfold prattLabelDepthAvg prattLabelActualSampleFullMean prattLabelActualSampleMass
    prattLabelActualSampleResidual
  change |(∑ a∈P,F.f (B a))/(P.card:ℝ)-(∑ a∈P,∑ f∈T a,p a f*F.f
    (1+∑ i,prattLabelTupleMass u f i*(B (f i).val+Real.log (prattLabelTupleMass u f i))))/(P.card:ℝ)|≤_
  rw [←sub_div,abs_div,abs_of_pos hN']
  refine (div_le_div_of_nonneg_right hLe hN'.le).trans_eq ?_
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,mul_one]
  change _ = (2*C+1)*(_/(P.card:ℝ)+_/(P.card:ℝ))+C*(1-_/(P.card:ℝ))+(2*C/δ)*(_/(P.card:ℝ))
  ring_nf
  field_simp [hN'.ne',hδ.ne'] <;> ring

#print axioms pratt_label_actual_sample_root_truncation
end
end Pratt
