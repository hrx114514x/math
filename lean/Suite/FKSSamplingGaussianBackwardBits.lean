import Suite.FKSSamplingGaussianForwardBits
import Suite.FKSSamplingGaussianInstrumented
import Suite.FKSSamplingExecutableNullCramer

namespace FKS
open scoped BigOperators
set_option linter.unusedSectionVars false
set_option maxHeartbeats 6200000
variable {I E : Type} [DecidableEq I] [Fintype I] [DecidableEq E] [Fintype E]

theorem sampling_rat_box_neg (q : ℚ) (B : ℤ) (h : samplingRationalBitsBox B q) :
    samplingRationalBitsBox B (-q) := by
  simpa [samplingRationalBitsBox,Rat.num_neg_eq_neg_num,Rat.den_neg_eq_den] using h

theorem sampling_rat_box_add (u v : ℚ) (B C : ℤ)
    (hu : samplingRationalBitsBox B u) (hv : samplingRationalBitsBox C v) :
    samplingRationalBitsBox (2*(B*C)) (u+v) := by
  simpa using sampling_rat_box_sub u (-v) B C hu (sampling_rat_box_neg v C hv)

theorem sampling_rat_box_div (u v : ℚ) (B C : ℤ) (hv0 : v≠0)
    (hu : samplingRationalBitsBox B u) (hv : samplingRationalBitsBox C v) :
    samplingRationalBitsBox (B*C) (u/v) := by
  have hU : (u.den:ℚ)≠0 := by exact_mod_cast u.den_pos.ne'
  have hV : (v.den:ℚ)≠0 := by exact_mod_cast v.den_pos.ne'
  have hn : v.num≠0 := fun H=>hv0 (by rw [← Rat.num_div_den v,H,Int.cast_zero,zero_div])
  have hnQ : (v.num:ℚ)≠0 := by exact_mod_cast hn
  have HE : u/v=((u.num*(v.den:ℤ):ℤ):ℚ)/(((u.den:ℤ)*v.num:ℤ):ℚ) := by
    push_cast
    conv_lhs => rw [← Rat.num_div_den u,← Rat.num_div_den v]
    field_simp [hU,hV,hnQ]
  rw [HE]
  apply sampling_rat_box_of_ratio
  · exact mul_ne_zero (by exact_mod_cast u.den_pos.ne') hn
  · rw [abs_mul,abs_of_nonneg (by positivity : (0:ℤ)≤v.den)]
    exact mul_le_mul hu.1 hv.2 (by positivity) ((abs_nonneg _).trans hu.1)
  · rw [abs_mul,abs_of_nonneg (by positivity : (0:ℤ)≤u.den)]
    exact mul_le_mul hu.2 hv.1 (abs_nonneg _) ((abs_nonneg _).trans hu.1)

theorem sampling_rat_box_zero {B : ℤ} (hB : 1≤B) : samplingRationalBitsBox B 0 := by
  constructor <;> norm_num <;> omega

theorem sampling_rat_box_one {B : ℤ} (hB : 1≤B) : samplingRationalBitsBox B 1 := by
  constructor <;> norm_num <;> omega

theorem sampling_rat_box_sum (s : Finset E) (q : E→ℚ) (B : ℤ) (hB : 1≤B)
    (h : ∀ e∈s,samplingRationalBitsBox B (q e)) :
    samplingRationalBitsBox ((2*B)^(s.card+1)) (∑ e∈s,q e) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.card_empty,zero_add,pow_one,Finset.sum_empty]
    exact sampling_rat_box_zero (by omega)
  | @insert e s he ih =>
    have hE := h e (Finset.mem_insert_self e s)
    have HS := ih (fun f hf=>h f (Finset.mem_insert_of_mem hf))
    rw [Finset.sum_insert he,Finset.card_insert_of_not_mem he]
    convert sampling_rat_box_add _ _ B _ hE HS using 2
    rw [pow_succ]
    ring

/-- The literal backward pass uses copies of final-solution coordinates
and forward pivot rows. This theorem bounds those operands, products,
dot sums, division, and final additions in normalized rational bits. -/
theorem sampling_exec_backward_arithmetic_boxes (A : I→E→ℤ) (ids : List I)
    (hIds : ∀ i,i∈ids) (cols : List E) (hNd : cols.Nodup)
    (hA : ∀ i e,|A i e|≤1) (d : E→ℚ)
    (hd : samplingExecNull cols (ids.map (fun i e=>(A i e:ℚ)))=some d) :
    let B := ((cols.length+1).factorial:ℤ)
    let C := ((Fintype.card E).factorial:ℤ)*((max 1 (Fintype.card I):ℕ):ℤ)^(Fintype.card E)
    let S := (2*(B*C))^(Fintype.card E+1)
    ∀ f∈(samplingExecNullInstrumented cols (ids.map (fun i e=>(A i e:ℚ)))).backward,
      (∀ e,samplingRationalBitsBox B (f.pivot e) ∧ samplingRationalBitsBox C (f.tail e) ∧
        samplingRationalBitsBox (B*C) (f.pivot e*f.tail e)) ∧
      (∀ sub : Finset E,samplingRationalBitsBox S (∑ e∈sub,f.pivot e*f.tail e)) ∧
      samplingRationalBitsBox (S*B) (-samplingQDot f.pivot f.tail/f.pivot f.col) ∧
      ∀ e,samplingRationalBitsBox (2*(C*(S*B)))
        (f.tail e+(-samplingQDot f.pivot f.tail/f.pivot f.col)*samplingQUnit f.col e) := by
  classical
  intro B C S f hf
  let R := ids.map (fun i e=>(A i e:ℚ))
  have hK (z : E→ℚ) : samplingRowKernel R z ↔ ∀ i,∑ e,(A i e:ℚ)*z e=0 := by
    constructor
    · intro h i
      exact h _ (List.mem_map.mpr ⟨i,hIds i,rfl⟩)
    · intro h r hr
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp hr
      exact h i
  obtain ⟨D,X,hD,hDC,hX,hCoord⟩ :=
    sampling_exec_bounded_null_cramer cols hNd R A hA hK d hd
  have hC : 1≤C := by
    have H : D≤C := hDC
    omega
  have hB : 1≤B := by
    change (1:ℤ)≤((cols.length+1).factorial:ℤ)
    exact_mod_cast (Nat.factorial_pos (cols.length+1))
  have hDBox (e : E) : samplingRationalBitsBox C (d e) := by
    rw [hCoord e]
    exact sampling_rat_box_of_ratio _ _ _ hD.ne' (hX e) (by rwa [abs_of_pos hD])
  obtain ⟨_,hVal,hSup,g,hg,hCG,hPG⟩ := sampling_exec_backward_trace_restriction cols R hNd d hd f hf
  have hG : g∈samplingExecGaussianForwardTrace cols R := by
    rw [← sampling_exec_null_instrumented_forward]
    exact hg
  obtain ⟨hTable,hPivot⟩ := sampling_exec_forward_arithmetic_boxes A ids cols hA g hG
  obtain ⟨hNonzero,_⟩ := hPivot f.pivot hPG
  have hp : f.pivot∈g.rows := by
    have H := (sampling_forward_trace_certified A ids cols g hG)
    obtain ⟨Q,iEq,iFin,U,hT,hDim,hR,hDef⟩ := H
    exact List.mem_of_find?_eq_some (hDef.symm.trans hPG)
  have hPivotBox (e : E) : samplingRationalBitsBox B (f.pivot e) := hTable _ hp e
  have hTailBox (e : E) : samplingRationalBitsBox C (f.tail e) := by
    by_cases hE : e∈f.tailCols
    · rw [hVal e hE]
      exact hDBox e
    · rw [hSup e hE]
      exact sampling_rat_box_zero hC
  have hTerm (e : E) : samplingRationalBitsBox (B*C) (f.pivot e*f.tail e) :=
    sampling_rat_box_mul _ _ _ _ (hPivotBox e) (hTailBox e)
  have hBC : 1≤B*C := by nlinarith only [hB,hC,mul_nonneg (sub_nonneg.mpr hB) (sub_nonneg.mpr hC)]
  have hSum (s : Finset E) :
      samplingRationalBitsBox S (∑ e∈s,f.pivot e*f.tail e) := by
    apply sampling_rat_box_mono _ (sampling_rat_box_sum s _ _ hBC (fun e _=>hTerm e))
    apply pow_le_pow_right₀ (by omega : (1:ℤ)≤2*(B*C))
    exact Nat.add_le_add_right (Finset.card_le_univ _) 1
  have hDot : samplingRationalBitsBox S (samplingQDot f.pivot f.tail) := hSum Finset.univ
  have hDiv : samplingRationalBitsBox (S*B) (-samplingQDot f.pivot f.tail/f.pivot f.col) :=
    sampling_rat_box_div _ _ _ _ (hCG ▸ hNonzero) (sampling_rat_box_neg _ _ hDot) (hPivotBox _)
  refine ⟨(fun e=>⟨hPivotBox e,hTailBox e,hTerm e⟩),hSum,hDiv,?_⟩
  intro e
  by_cases H : e=f.col
  · simp only [samplingQUnit,H,if_true,mul_one]
    exact sampling_rat_box_add _ _ _ _ (hTailBox f.col) hDiv
  · simp only [samplingQUnit,H,if_false,mul_zero,add_zero]
    apply sampling_rat_box_mono _ (hTailBox e)
    have HS : 1≤S := one_le_pow₀ (by omega : (1:ℤ)≤2*(B*C))
    have HW : 1≤S*B := by nlinarith only [HS,hB,mul_nonneg (sub_nonneg.mpr HS) (sub_nonneg.mpr hB)]
    have HH := mul_le_mul_of_nonneg_left HW (show 0≤C by omega)
    nlinarith only [HH,hC]

#print axioms sampling_exec_backward_arithmetic_boxes
end FKS
