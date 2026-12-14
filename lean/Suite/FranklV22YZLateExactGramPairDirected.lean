import Suite.FranklV22YZLateOriginalFullGramGap
import Suite.FranklV22YZLatePaidPairBox

namespace FranklV22YZLateExactGramPairDirected
open Real Set
open FranklV22YZIntervals
open FranklV22YZEarlyTangent (A0)
open FranklV22YZLateOriginalFullGramGap (gramGap actual_full_gap_from_nearest_edges)
open FranklV22YZLateAtomBox (A0Box A0Box_sound)
open FranklV22YZLatePaidPairBox (rationalBend)
open FranklV22YZLateOuterPairBoxes
open FranklV22YZLatePairTailSeries (S29_mixed_kernel_gap)

def exactGapLower (X Y : QInterval) : ℚ :=
  if 0<X.hi ∧ X.hi≤Y.lo ∧ Y.lo≤1 then
    match A0Box (point (X.hi*Y.lo)), A0Box (point (X.hi*X.hi)), A0Box (point (Y.lo*Y.lo)) with
    | some C,some A,some B => max 0 (2*C.lo-A.hi-B.hi)
    | _,_,_ => 0
  else 0

theorem exactGapLower_nonneg (X Y : QInterval) : 0≤exactGapLower X Y := by
  unfold exactGapLower
  split
  · split <;> simp
  · exact le_rfl

theorem exactGapLower_sound {X Y : QInterval} {x y : ℝ}
    (Hx : Holds X x) (Hy : Holds Y y) (x0 : x∈Set.Ioc (0:ℝ) 1) (y0 : y∈Set.Ioc (0:ℝ) 1) :
    (exactGapLower X Y:ℝ)≤gramGap x y := by
  have N : 0≤gramGap x y := (div_nonneg (sq_nonneg (x-y)) (by norm_num)).trans (S29_mixed_kernel_gap x0 y0)
  unfold exactGapLower
  split
  · next L =>
    have A : (X.hi:ℝ)∈Set.Ioc 0 1 := ⟨Rat.cast_pos.mpr L.1,by exact_mod_cast (L.2.1.trans L.2.2)⟩
    have B : (Y.lo:ℝ)∈Set.Ioc 0 1 := ⟨Rat.cast_pos.mpr (L.1.trans_le L.2.1),by exact_mod_cast L.2.2⟩
    have F := actual_full_gap_from_nearest_edges x0 A B y0 Hx.2 (Rat.cast_le.mpr L.2.1) Hy.1
    split
    · next C a b EC EA EB =>
      have K := (A0Box_sound (point_ok _) EC).1
      have S := (A0Box_sound (point_ok _) EA).2
      have T := (A0Box_sound (point_ok _) EB).2
      push_cast at K S T ⊢
      apply max_le N
      apply le_trans _ F
      unfold gramGap
      linarith only [K,S,T]
    · simpa only [Rat.cast_zero] using N
  · simpa only [Rat.cast_zero] using N

def exactGramPairEvalLower (AI X Y W : QInterval) (c f g : ℚ) : ℚ :=
  let R := (max 0 AI.lo)*(exactGapLower X Y)
  c+min (rationalBend f g R W.lo) (rationalBend f g R W.hi)

theorem exactGramPairEvalLower_sound {AI X Y W : QInterval} {c f g : ℚ}
    {α γ m k τ δ β η extra x y w : ℝ}
    (CA : Holds AI α) (A : 0≤α) (HX : Holds X x) (HY : Holds Y y) (HW : Holds W w)
    (X0 : x∈Set.Ioc (0:ℝ) 1) (Y0 : y∈Set.Ioc (0:ℝ) 1) (W0 : w∈Set.Icc (0:ℝ) 1)
    (F : (f:ℝ)≤atomicSite α γ m k τ δ β η x)
    (G : (g:ℝ)≤atomicSite α γ m k τ δ β η y)
    (C : (c:ℝ)≤γ*(k-τ^2)-extra-η) :
    (exactGramPairEvalLower AI X Y W c f g:ℝ)≤twoAtoms α γ m k τ δ β η extra x y w := by
  let r : ℝ := (max 0 (AI.lo:ℝ))*(exactGapLower X Y:ℝ)
  have R0 : 0≤r := mul_nonneg (le_max_left _ _) (Rat.cast_nonneg.mpr (exactGapLower_nonneg X Y))
  have R : r≤α*gramGap x y :=
    mul_le_mul (max_le A CA.1) (exactGapLower_sound HX HY X0 Y0)
      (Rat.cast_nonneg.mpr (exactGapLower_nonneg X Y)) A
  have B := blend_endpoint_sound (f:=(f:ℝ)) (g:=(g:ℝ)) R0
    (show w∈Set.Icc (W.lo:ℝ) (W.hi:ℝ) from HW)
  rw [atom_expansion_exact]
  unfold exactGramPairEvalLower rationalBend
  push_cast
  change (c:ℝ)+min (bend (f:ℝ) (g:ℝ) r (W.lo:ℝ)) (bend (f:ℝ) (g:ℝ) r (W.hi:ℝ))≤_
  apply add_le_add C
  apply B.trans
  change bend (f:ℝ) (g:ℝ) r w ≤
    bend (atomicSite α γ m k τ δ β η x) (atomicSite α γ m k τ δ β η y) (α*gramGap x y) w
  unfold bend
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left F W0.1)
    (mul_le_mul_of_nonneg_left G (sub_nonneg.mpr W0.2)))
    (mul_le_mul_of_nonneg_left R (mul_nonneg W0.1 (sub_nonneg.mpr W0.2)))

end FranklV22YZLateExactGramPairDirected
#print axioms FranklV22YZLateExactGramPairDirected.exactGramPairEvalLower_sound
