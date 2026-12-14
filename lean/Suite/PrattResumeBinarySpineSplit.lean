import Suite.PrattResumeBinaryIIDTree
namespace Pratt
open MeasureTheory Set
open scoped ENNReal BigOperators
noncomputable section

def binarySpineIndex : List Bool → ℕ ⊕ (ℕ × List Bool)
  | [] => Sum.inl 0
  | false::w => Sum.inr (0,w)
  | true::w =>
    match binarySpineIndex w with
    | Sum.inl n => Sum.inl (n+1)
    | Sum.inr (n,v) => Sum.inr (n+1,v)

def binarySpineWord : ℕ ⊕ (ℕ × List Bool) → List Bool
  | Sum.inl n => List.replicate n true
  | Sum.inr (n,w) => List.replicate n true ++ false::w

def binarySpineIndexEquiv : List Bool ≃ ℕ ⊕ (ℕ × List Bool) where
  toFun := binarySpineIndex
  invFun := binarySpineWord
  left_inv := by
    intro w
    induction w with
    | nil => rfl
    | cons b w ih =>
      cases b
      · rfl
      · cases h : binarySpineIndex w with
        | inl n =>
          rw [h] at ih
          simpa [binarySpineIndex,h,binarySpineWord,List.replicate_succ] using congrArg (List.cons true) ih
        | inr q =>
          obtain ⟨n,v⟩ := q
          rw [h] at ih
          simpa [binarySpineIndex,h,binarySpineWord,List.replicate_succ] using congrArg (List.cons true) ih
  right_inv := by
    rintro (n|⟨n,w⟩)
    · induction n with
      | zero => rfl
      | succ n ih =>
        change (match binarySpineIndex (binarySpineWord (Sum.inl n)) with
          | Sum.inl k => Sum.inl (k+1)
          | Sum.inr (k,v) => Sum.inr (k+1,v)) = Sum.inl (n+1)
        rw [ih]
    · induction n with
      | zero => rfl
      | succ n ih =>
        change (match binarySpineIndex (binarySpineWord (Sum.inr (n,w))) with
          | Sum.inl k => Sum.inl (k+1)
          | Sum.inr (k,v) => Sum.inr (k+1,v)) = Sum.inr (n+1,w)
        rw [ih]

def binarySpineSplit (ω : List Bool → ℝ) : (ℕ → ℝ) × ((ℕ × List Bool) → ℝ) :=
  (fun n=>ω (List.replicate n true),fun p=>ω (List.replicate p.1 true ++ false::p.2))

theorem binarySpineSplit_preserving :
  MeasurePreserving binarySpineSplit (binaryIID (List Bool))
    ((binaryIID ℕ).prod (binaryIID (ℕ × List Bool))) := by
  let G := MeasurableEquiv.piCongrLeft (fun _ : ℕ ⊕ (ℕ × List Bool) => ℝ) binarySpineIndexEquiv
  let F : ((ℕ ⊕ (ℕ × List Bool)) → ℝ) → (ℕ → ℝ) × ((ℕ × List Bool) → ℝ) :=
    fun x => (fun n => x (Sum.inl n), fun p => x (Sum.inr p))
  have hF : Measurable F :=
    (measurable_pi_lambda _ fun _=>measurable_pi_apply _).prodMk
      (measurable_pi_lambda _ fun _=>measurable_pi_apply _)
  have hG : (binaryIID (List Bool)).map G = binaryIID (ℕ ⊕ (ℕ × List Bool)) := by
    unfold binaryIID
    simpa [G] using (Measure.infinitePi_map_piCongrLeft
      (fun _ : ℕ ⊕ (ℕ × List Bool) => prattBinaryUnitUniform) binarySpineIndexEquiv)
  have e : binarySpineSplit = F ∘ G := by
    funext ω
    apply Prod.ext <;> funext n <;>
      simp only [Function.comp_apply,F,G,binarySpineSplit,MeasurableEquiv.coe_piCongrLeft,
        Equiv.piCongrLeft_apply_eq_cast,cast_eq] <;> rfl
  refine ⟨e ▸ hF.comp G.measurable,?_⟩
  rw [e,←Measure.map_map hF G.measurable,hG,←binaryIID_sum_product,
    Measure.map_map hF binaryMergeSum_measurable]
  have ef : F ∘ binaryMergeSum = id := by funext x; rfl
  rw [ef,Measure.map_id]
#print axioms binarySpineSplit_preserving
end
end Pratt
