import Suite.PrattResumeBinaryModelContraction
import Mathlib.Probability.ProductMeasure
namespace Pratt
open MeasureTheory Set
open scoped ENNReal BigOperators
noncomputable section
set_option maxHeartbeats 1100000

def binaryIID (I : Type*) : Measure (I→ℝ) :=
  Measure.infinitePi (fun _ : I => prattBinaryUnitUniform)

instance (I : Type*) : IsProbabilityMeasure (binaryIID I) := by
  unfold binaryIID
  infer_instance

def binaryMergeSum {I J : Type*} (p : (I→ℝ)×(J→ℝ)) :
    (I⊕J)→ℝ := Sum.elim p.1 p.2

theorem binaryMergeSum_measurable {I J : Type*} :
    Measurable (binaryMergeSum : ((I→ℝ)×(J→ℝ))→(I⊕J)→ℝ) := by
  apply measurable_pi_lambda
  intro i
  cases i with
  | inl i => exact (measurable_pi_apply i).comp measurable_fst
  | inr i => exact (measurable_pi_apply i).comp measurable_snd

theorem binaryIID_sum_product {I J : Type*} :
    ((binaryIID I).prod (binaryIID J)).map binaryMergeSum = binaryIID (I⊕J) := by
  classical
  unfold binaryIID
  apply Measure.eq_infinitePi
  intro s t ht
  have hL : ∀ i∈s.toLeft,MeasurableSet (t (Sum.inl i)) := fun i hi=>ht _ (Finset.mem_toLeft.mp hi)
  have hR : ∀ i∈s.toRight,MeasurableSet (t (Sum.inr i)) := fun i hi=>ht _ (Finset.mem_toRight.mp hi)
  rw [Measure.map_apply binaryMergeSum_measurable (MeasurableSet.pi (Finset.countable_toSet _) ht)]
  have h : binaryMergeSum ⁻¹' (Set.pi (↑s : Set (I⊕J)) t) =
    (Set.pi (↑s.toLeft : Set I) (fun i=>t (Sum.inl i))) ×ˢ
      (Set.pi (↑s.toRight : Set J) (fun i=>t (Sum.inr i))) := by
    ext p
    change (∀ i∈s,binaryMergeSum p i∈t i) ↔
      (∀ i∈s.toLeft,p.1 i∈t (Sum.inl i)) ∧ (∀ i∈s.toRight,p.2 i∈t (Sum.inr i))
    constructor
    · intro e
      exact ⟨fun i hi=>e _ (Finset.mem_toLeft.mp hi),fun i hi=>e _ (Finset.mem_toRight.mp hi)⟩
    · rintro ⟨a,b⟩ i hi
      cases i with
      | inl i => exact a i (Finset.mem_toLeft.mpr hi)
      | inr i => exact b i (Finset.mem_toRight.mpr hi)
  rw [h, Measure.prod_prod,Measure.infinitePi_pi _ hL,Measure.infinitePi_pi _ hR,
    Finset.prod_sum_eq_prod_toLeft_mul_prod_toRight]

theorem binaryIID_unit :
    prattBinaryUnitUniform.map (fun x : ℝ => fun _ : Unit => x)=binaryIID Unit := by
  classical
  unfold binaryIID
  apply Measure.eq_infinitePi
  intro s t ht
  have mc : Measurable (fun x : ℝ=>fun _ : Unit=>x) :=
    measurable_pi_lambda _ fun _=>measurable_id
  rw [Measure.map_apply mc (MeasurableSet.pi (Finset.countable_toSet _) ht)]
  by_cases h : () ∈ s
  · have es : s={()} := by
      ext i
      cases i
      simp [h]
    rw [es,Finset.prod_singleton]
    congr 1
    ext x
    simp [Set.mem_pi]
  · have es : s=∅ := by
      apply Finset.eq_empty_iff_forall_not_mem.mpr
      intro i
      cases i
      exact h
    have hπ : Set.pi (∅ : Set Unit) t = Set.univ := by ext x; simp [Set.mem_pi]
    simp [es,hπ]

def binaryTreeIndexEquiv : List Bool ≃ Unit⊕(List Bool⊕List Bool) where
  toFun
    | [] => Sum.inl ()
    | false::x => Sum.inr (Sum.inl x)
    | true::x => Sum.inr (Sum.inr x)
  invFun
    | Sum.inl _ => []
    | Sum.inr (Sum.inl x) => false::x
    | Sum.inr (Sum.inr x) => true::x
  left_inv := by intro x; cases x with | nil => rfl | cons i x => cases i <;> rfl
  right_inv := by
    rintro (u| (x|x))
    · cases u; rfl
    · rfl
    · rfl

def binaryTreeSplit (x : List Bool→ℝ) : ℝ×((List Bool→ℝ)×(List Bool→ℝ)) :=
  (x [], (fun w=>x (false::w)), (fun w=>x (true::w)))

def binaryTreeMerge (x : ℝ×((List Bool→ℝ)×(List Bool→ℝ))) : List Bool→ℝ
  | [] => x.1
  | false::w => x.2.1 w
  | true::w => x.2.2 w

theorem binaryTreeSplit_measurable : Measurable binaryTreeSplit :=
  (measurable_pi_apply []).prodMk
    ((measurable_pi_lambda _ fun _ => measurable_pi_apply _).prodMk
      (measurable_pi_lambda _ fun _ => measurable_pi_apply _))

theorem binaryTreeMerge_measurable : Measurable binaryTreeMerge := by
  apply measurable_pi_lambda
  intro w
  cases w with
  | nil => exact measurable_fst
  | cons i w =>
    cases i
    · exact (measurable_pi_apply w).comp (measurable_fst.comp measurable_snd)
    · exact (measurable_pi_apply w).comp (measurable_snd.comp measurable_snd)

theorem binaryTreeMerge_map :
    (prattBinaryUnitUniform.prod ((binaryIID (List Bool)).prod (binaryIID (List Bool)))).map
      binaryTreeMerge = binaryIID (List Bool) := by
  let F : ℝ×((List Bool→ℝ)×(List Bool→ℝ)) →
      (Unit→ℝ)×((List Bool⊕List Bool)→ℝ) :=
    Prod.map (fun x : ℝ=>fun _ : Unit=>x) binaryMergeSum
  have mF : Measurable F := (measurable_pi_lambda _ fun _=>measurable_id).prodMap
    binaryMergeSum_measurable
  have m1 := Measure.map_prod_map (f:=fun x : ℝ=>fun _ : Unit=>x) (g:=binaryMergeSum)
    prattBinaryUnitUniform ((binaryIID (List Bool)).prod (binaryIID (List Bool)))
    (measurable_pi_lambda _ fun _=>measurable_id) binaryMergeSum_measurable
  let G := (MeasurableEquiv.piCongrLeft (fun _ : List Bool=>ℝ)
    binaryTreeIndexEquiv.symm)
  have mG : Measurable G := G.measurable
  have e : binaryTreeMerge=(G ∘ binaryMergeSum) ∘ F := by
    funext x w
    simp only [Function.comp_apply,G,MeasurableEquiv.coe_piCongrLeft,
      Equiv.piCongrLeft_apply_eq_cast,cast_eq,Equiv.symm_symm]
    cases w with
    | nil => rfl
    | cons b w => cases b <;> rfl
  have hG : (binaryIID (Unit⊕(List Bool⊕List Bool))).map G=binaryIID (List Bool) := by
    unfold binaryIID
    simpa [G] using (Measure.infinitePi_map_piCongrLeft
      (fun _ : List Bool=>prattBinaryUnitUniform) binaryTreeIndexEquiv.symm)
  rw [e,←Measure.map_map (mG.comp binaryMergeSum_measurable) mF,
    ←Measure.map_map mG binaryMergeSum_measurable]
  change (((prattBinaryUnitUniform.prod ((binaryIID (List Bool)).prod (binaryIID (List Bool)))).map
    (Prod.map (fun x : ℝ=>fun _ : Unit=>x) binaryMergeSum)).map binaryMergeSum).map G=_
  rw [←m1,binaryIID_unit,binaryIID_sum_product,binaryIID_sum_product,hG]

theorem binaryTreeSplit_preserving :
    MeasurePreserving binaryTreeSplit (binaryIID (List Bool))
      (prattBinaryUnitUniform.prod ((binaryIID (List Bool)).prod (binaryIID (List Bool)))) := by
  refine ⟨binaryTreeSplit_measurable,?_⟩
  nth_rw 1 [←binaryTreeMerge_map]
  rw [Measure.map_map binaryTreeSplit_measurable binaryTreeMerge_measurable]
  have h : binaryTreeSplit ∘ binaryTreeMerge=id := by
    funext x
    rfl
  rw [h,Measure.map_id]

#print axioms binaryTreeSplit_preserving
end
end Pratt
