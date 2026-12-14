import Suite.PPTV22PureProjector
import Suite.PPTV22CompactHull

namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators ComplexOrder
noncomputable section
variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
local notation "C" => Matrix (A×B) (A×B) ℂ

def unitQuad (D : Type) [Fintype D] : Set (D→ℂ) := {u | quadSize u≤1}

theorem compact_unitQuad (D : Type) [Fintype D] : IsCompact (unitQuad D) := by
  have hc : Continuous (quadSize : (D→ℂ)→ℝ) := by unfold quadSize; fun_prop
  have hclosed : IsClosed (unitQuad D) := isClosed_le hc continuous_const
  apply (isCompact_closedBall (0:D→ℂ) 1).of_isClosed_subset hclosed
  intro u hu
  change quadSize u≤1 at hu
  rw [Metric.mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg zero_le_one]
  intro i
  have hi := Finset.single_le_sum (f := fun j => Complex.normSq (u j))
    (fun j _ => Complex.normSq_nonneg _) (Finset.mem_univ i)
  have z := hi.trans hu
  change Complex.normSq (u i)≤1 at z
  rw [← Complex.sq_norm] at z
  nlinarith [norm_nonneg (u i)]

def localUnitProjectors (A B : Type) [Fintype A] [Fintype B] : Set (Matrix (A×B) (A×B) ℂ) :=
  (fun p : (A→ℂ) × (B→ℂ) => pureProductProjector p.1 p.2) '' (unitQuad A ×ˢ unitQuad B)

theorem compact_localUnitProjectors : IsCompact (localUnitProjectors A B) := by
  apply ((compact_unitQuad A).prod (compact_unitQuad B)).image
  unfold pureProductProjector pairOuter prodVec
  fun_prop

theorem unitProjectors_zero : (0:C)∈localUnitProjectors A B :=
  ⟨(0,0),⟨by simp [unitQuad,quadSize],by simp [unitQuad,quadSize]⟩,by ext i j; simp [pureProductProjector,pairOuter,prodVec]⟩

theorem unitProjectors_sep : localUnitProjectors A B ⊆ {X:C | productSeparable X} := by
  rintro _ ⟨⟨a,b⟩,_,rfl⟩
  exact ⟨1,fun _ => a,fun _ => b,fun _ => 1,fun _ => zero_le_one,by simp [pureProductProjector]⟩

theorem productSeparable_isConvex : Convex ℝ {X:C | productSeparable X} := by
  intro x hx y hy a b ha hb _
  exact productSeparable_add _ _ (productSeparable_nonneg_smul _ hx _ ha)
    (productSeparable_nonneg_smul _ hy _ hb)

theorem in_normalized_compact_hull (X : C) (s : ℝ) (hs : 0<s)
    (htr : X.trace.re≤s) (h : productSeparable X) :
    s⁻¹•X∈convexHull ℝ (localUnitProjectors A B) := by
  obtain ⟨n,a,b,w,wp,rfl⟩ := h
  choose p hp hpt u v hu hv huv using (fun i => pure_product_one_trace (a i) (b i))
  let M (i : Fin n) := pureProductProjector (u i) (v i)
  let r (i : Fin n) := w i*p i/s
  have term (i : Fin n) :
      (w i:ℂ)•pairOuter (prodVec (a i) (b i)) (prodVec (a i) (b i)) = (w i*p i:ℝ)•M i := by
    change (w i:ℂ)•pureProductProjector (a i) (b i) = (w i*p i:ℝ)•M i
    rw [huv]
    simp [Complex.real_smul,smul_smul,M]
  simp_rw [term]
  have total : ∑ i,w i*p i≤s := by
    simp only [Matrix.trace_sum,Complex.re_sum,Matrix.trace_smul,smul_eq_mul,
      Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at htr
    change (∑ i, w i*(pureProductProjector (a i) (b i)).trace.re)≤s at htr
    simpa only [← hpt] using htr
  have sum_r : ∑ i,r i≤1 := by
    simp only [r,← Finset.sum_div]
    exact (div_le_iff₀ hs).mpr (by simpa using total)
  let g : Fin (n+1)→C := Fin.cons 0 M
  let t : Fin (n+1)→ℝ := Fin.cons (1-∑ i,r i) r
  have inH := (convex_convexHull ℝ (localUnitProjectors A B)).sum_mem
    (t := Finset.univ) (w := t) (z := g)
    (fun i _ => by
      cases i using Fin.cases with
      | zero => exact sub_nonneg.mpr sum_r
      | succ j => exact div_nonneg (mul_nonneg (wp j) (hp j)) hs.le)
    (by rw [Fin.sum_univ_succ]; simp [t])
    (fun i _ => by
      apply subset_convexHull
      cases i using Fin.cases with
      | zero => exact unitProjectors_zero
      | succ i => exact ⟨(u i,v i),⟨hu i,hv i⟩,rfl⟩)
  rw [Fin.sum_univ_succ] at inH
  simp only [g,t,Fin.cons_zero,Fin.cons_succ,smul_zero,zero_add] at inH
  simpa only [r,Finset.smul_sum,smul_smul,div_eq_mul_inv,mul_comm] using inH

theorem bounded_sep_iff (s : ℝ) (hs : 0<s) (X : C) (ht : X.trace.re≤s) :
    productSeparable X ↔ s⁻¹•X∈convexHull ℝ (localUnitProjectors A B) := by
  constructor
  · exact in_normalized_compact_hull X s hs ht
  · intro hh
    have hsep := (convexHull_min unitProjectors_sep productSeparable_isConvex) hh
    have z := productSeparable_nonneg_smul _ hsep _ hs.le
    change productSeparable (s•(s⁻¹•X)) at z
    rwa [smul_smul,mul_inv_cancel₀ hs.ne',one_smul] at z

#print axioms bounded_sep_iff
end
end LeanSuite.PPTSlot
