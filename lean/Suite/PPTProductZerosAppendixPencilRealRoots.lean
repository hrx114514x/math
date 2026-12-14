import Suite.PPTProductZerosRectangularOriginalSeed

open Set
namespace LeanSuite.PPTSlot
set_option maxHeartbeats 400000

def pencilAppendixCoefficients : List ℤ :=
  [-634806254309326848,191043693539435520,73511124131946624,
    -7865797272400832,-3210570708272480,-103475784391488,34019105915010,3365031134273,
    33697560144,-9982417388,-555165868,-7402650,288672,12628,186,1]

def pencilAppendixBreakpoints : Fin 16 → ℤ :=
  ![-49,-44,-38,-35,-29,-22,-19,-15,-11,-8,-2,3,6,12,24,33]

def pencilAppendixEval {R : Type} [Ring R] (t : R) : List ℤ → R
  | [] => 0
  | c::cs => (c : R)+t*pencilAppendixEval t cs

private theorem pencilAppendixEval_cast (t : ℤ) (p : List ℤ) :
    pencilAppendixEval (t : ℝ) p = (pencilAppendixEval t p : ℤ) := by
  induction p with
  | nil => simp [pencilAppendixEval]
  | cons c cs ih => simp [pencilAppendixEval, ih]

private theorem pencilAppendixEval_continuous (p : List ℤ) :
    Continuous (fun t : ℝ => pencilAppendixEval t p) := by
  induction p with
  | nil => exact continuous_const
  | cons c cs ih => exact continuous_const.add (continuous_id.mul ih)

theorem pencil_appendix_exact_integer_sign_changes :
    ∀ i : Fin 15, pencilAppendixBreakpoints i.castSucc < pencilAppendixBreakpoints i.succ ∧
      pencilAppendixEval (pencilAppendixBreakpoints i.castSucc) pencilAppendixCoefficients *
      pencilAppendixEval (pencilAppendixBreakpoints i.succ) pencilAppendixCoefficients < (0:ℤ) := by
  native_decide

private theorem pencil_appendix_sign_crossing (f : ℝ→ℝ) (c : Continuous f)
    (x y : ℝ) (xy : x < y) (h : f x*f y < 0) :
    ∃ t ∈ Ioo x y, f t = 0 := by
  have nx : f x ≠ 0 := fun e => by rw [e,zero_mul] at h; exact (lt_irrefl _ h)
  have ny : f y ≠ 0 := fun e => by rw [e,mul_zero] at h; exact (lt_irrefl _ h)
  obtain ⟨t,ht,hz⟩ : ∃ t ∈ Icc x y, f t = 0 := by
    rcases mul_neg_iff.mp h with ⟨hxp,hyn⟩ | ⟨hxn,hyp⟩
    · exact intermediate_value_Icc' xy.le c.continuousOn ⟨hyn.le,hxp.le⟩
    · exact intermediate_value_Icc xy.le c.continuousOn ⟨hxn.le,hyp.le⟩
  refine ⟨t, ⟨lt_of_le_of_ne ht.1 ?_, lt_of_le_of_ne ht.2 ?_⟩,hz⟩
  · intro e; exact nx (e ▸ hz)
  · intro e; exact ny (e ▸ hz)

/-- The published coefficient list has a genuine real zero strictly between
every pair of adjacent published integer breakpoints. -/
theorem pencil_appendix_real_roots_in_all_reported_intervals (i : Fin 15) :
    ∃ t ∈ Ioo (pencilAppendixBreakpoints i.castSucc : ℝ)
      (pencilAppendixBreakpoints i.succ : ℝ),
      pencilAppendixEval t pencilAppendixCoefficients = 0 := by
  apply pencil_appendix_sign_crossing _ (pencilAppendixEval_continuous _)
  · exact_mod_cast (pencil_appendix_exact_integer_sign_changes i).1
  · rw [pencilAppendixEval_cast,pencilAppendixEval_cast]
    exact_mod_cast (pencil_appendix_exact_integer_sign_changes i).2

#print axioms pencil_appendix_real_roots_in_all_reported_intervals
end LeanSuite.PPTSlot

