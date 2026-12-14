import Suite.FranklV22YZLateFastDirectedCoordinate
import Suite.FranklV22YZLateAllowance136ActualCompact

namespace FranklV22YZLateFastRawAtom
open Real Set
open FranklV22YZLateFastDirectedCoordinate (fastA0Box fastA0Box_sound)
open FranklV22YZIntervals FranklV22YZEarlyActualJet
open FranklV22YZEarlyOrientationTile (runQ runR run_ok)
open FranklV22YZLateOuterNumerator (A0_antitone_actual)
open FranklV22YZLateOuterMixedBoxes
open FranklV22YZLateOuterPairBoxes (atomicSite)
open FranklV22YZEarlyTangent (A0)
open FranklV22YZEarlyRawTransfer (bitEntropy_eq_bin)
open FranklV10MaskedConstants (bitEntropy)

def atomSiteLower (AI G M K Tau Delta Beta Eta X : QInterval) : Option ℚ := do
  if 0<M.lo ∧ 0<X.lo then
    let B ← fastA0Box (sqI X)
    let A ← fastA0Box X
    let P ← mixedPriceLower (rdiv X M) (sub B K) Tau (point 0.09) Delta M
    return (sub (rmul AI B) (rmul Beta A)).lo+(rmul G (point P)).lo+(rdiv (rmul Eta M) X).lo
  else none

theorem atomSiteLower_sound {AI G M K Tau Delta Beta Eta X : QInterval}
    {α γ m k τ δ β η x : ℝ} {l : ℚ}
    (hA : Holds AI α) (hG : Holds G γ) (hM : Holds M m) (hK : Holds K k)
    (hT : Holds Tau τ) (hD : Holds Delta δ) (hB : Holds Beta β) (hE : Holds Eta η)
    (hX : Holds X x) (gp : 0≤γ)
    (H : atomSiteLower AI G M K Tau Delta Beta Eta X=some l) :
    (l:ℝ)≤atomicSite α γ m k τ δ β η x := by
  unfold atomSiteLower at H
  split at H
  · next hp =>
    cases EB : fastA0Box (sqI X) with
    | none => simp [EB] at H
    | some B =>
      cases EA : fastA0Box X with
      | none => simp [EB,EA] at H
      | some A =>
        cases EP : mixedPriceLower (rdiv X M) (sub B K) Tau (point 0.09) Delta M with
        | none => simp [EB,EA,EP] at H
        | some P =>
          have Eq : (sub (rmul AI B) (rmul Beta A)).lo+(rmul G (point P)).lo+
              (rdiv (rmul Eta M) X).lo=l := by simpa [EB,EA,EP] using H
          have HBB := fastA0Box_sound (sqI_ok hX) EB
          simp only [pow_two] at HBB
          have HAA := fastA0Box_sound hX EA
          have RL := mixedPriceLower_sound (rdiv_ok hX hM hp.1) (sub_ok HBB hK) hT
            (point_ok 0.09) hD hM (div_pos (posH hX hp.2) (posH hM hp.1)) EP
          rw [←Eq]
          push_cast
          have a := (sub_ok (rmul_ok hA HBB) (rmul_ok hB HAA)).1
          have b := (rmul_ok hG (point_ok P)).1.trans (mul_le_mul_of_nonneg_left RL gp)
          have c := (rdiv_ok (rmul_ok hE hM) hX hp.2).1
          unfold atomicSite
          rw [Rat.cast_ofScientific] at b
          linarith only [a,b,c]
  · contradiction

end FranklV22YZLateFastRawAtom
#print axioms FranklV22YZLateFastRawAtom.atomSiteLower_sound


namespace FranklV22YZLateFastRawWeight
open Real Set
open FranklV22YZIntervals FranklV22YZEarlyActualJet
open FranklV22YZEarlyTangent (A0)
open FranklV22YZLateFastDirectedCoordinate (fastA0Box fastA0Box_sound)

def unitBox : QInterval := ⟨0,1⟩
def intersectUnit (W : QInterval) : QInterval := ⟨max 0 W.lo,min 1 W.hi⟩

def weightBox (Q X Y : QInterval) : QInterval :=
  match fastA0Box Q, fastA0Box X, fastA0Box Y with
  | some e,some a,some b =>
    let W := sub a b
    if 0<W.lo then intersectUnit (rdiv (sub e b) W) else unitBox
  | _,_,_ => unitBox

theorem weightBox_closed (Q X Y : QInterval) : 0≤(weightBox Q X Y).lo ∧ (weightBox Q X Y).hi≤1 := by
  unfold weightBox
  split
  · dsimp only
    split
    · exact ⟨le_max_left _ _,min_le_left _ _⟩
    · norm_num [unitBox]
  · norm_num [unitBox]

theorem intersectUnit_sound {W : QInterval} {w : ℝ} (H : Holds W w)
    (W0 : w∈Icc (0:ℝ) 1) : Holds (intersectUnit W) w := by
  unfold Holds intersectUnit
  push_cast
  exact ⟨max_le W0.1 H.1,le_min W0.2 H.2⟩

theorem weightBox_sound {Q X Y : QInterval} {q x y w : ℝ}
    (HQ : Holds Q q) (HX : Holds X x) (HY : Holds Y y) (W : w∈Icc (0:ℝ) 1)
    (E : w*A0 x+(1-w)*A0 y=A0 q) : Holds (weightBox Q X Y) w := by
  have trivial : Holds unitBox w := by simpa [Holds,unitBox] using W
  unfold weightBox
  split
  · next F A B hF hA hB =>
    dsimp only
    split
    · next pos =>
      have D := sub_ok (fastA0Box_sound HX hA) (fastA0Box_sound HY hB)
      have P := rdiv_ok (sub_ok (fastA0Box_sound HQ hF) (fastA0Box_sound HY hB)) D pos
      have En : (A0 q-A0 y)/(A0 x-A0 y)=w := by
        apply (div_eq_iff (posH D pos).ne').2
        rw [←E]
        ring
      rw [En] at P
      exact intersectUnit_sound P W
    · exact trivial
  · exact trivial

end FranklV22YZLateFastRawWeight
#print axioms FranklV22YZLateFastRawWeight.weightBox_sound


namespace FranklV22YZLateFastRawGram
open Real Set
open FranklV22YZIntervals
open FranklV22YZEarlyTangent (A0)
open FranklV22YZLateOriginalFullGramGap (gramGap actual_full_gap_from_nearest_edges)
open FranklV22YZLateFastDirectedCoordinate (fastA0Box fastA0Box_sound)
open FranklV22YZLatePaidPairBox (rationalBend)
open FranklV22YZLateOuterPairBoxes
open FranklV22YZLatePairTailSeries (S29_mixed_kernel_gap)

def exactGapLower (X Y : QInterval) : ℚ :=
  if 0<X.hi ∧ X.hi≤Y.lo ∧ Y.lo≤1 then
    match fastA0Box (point (X.hi*Y.lo)), fastA0Box (point (X.hi*X.hi)), fastA0Box (point (Y.lo*Y.lo)) with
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
      have K := (fastA0Box_sound (point_ok _) EC).1
      have S := (fastA0Box_sound (point_ok _) EA).2
      have T := (fastA0Box_sound (point_ok _) EB).2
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

end FranklV22YZLateFastRawGram
#print axioms FranklV22YZLateFastRawGram.exactGramPairEvalLower_sound


namespace FranklV22YZLateFastRawPaidPair
open Real Set
open FranklV22YZIntervals
open FranklV22YZLateFastRawAtom (atomSiteLower atomSiteLower_sound)
open FranklV22YZLateOuterRowCoefficients
open FranklV22YZLateFirstOuterConfig (trueK trueDelta trueIndependent αI compareM)
open FranklV22YZLateFirstOuterCompact (gammaI)
open FranklV22YZLateOuterFittedScore (indepWeight)
open FranklV22YZLateOuterNumerator (beta offset)
open FranklV22YZEarlyTangent (A0)
open FranklV22YZEarlyRawTransfer (sourceΓ)
open FranklV22YZLateOuterPairBoxes (twoAtoms)
open FranklV22YZLateFastRawWeight (weightBox weightBox_sound)
open FranklV22YZLateFastRawGram

def atomRow (r : Row) (B : RowI) (X : QInterval) : Option ℚ :=
  atomSiteLower B.nA gammaI (point r.m) B.nK (point r.tau) B.nD B.nB (point r.eta) X

def pairRowAt (r : Row) (B : RowI) (Q X Y : QInterval) : Option ℚ := do
  let f ← atomRow r B X
  let g ← atomRow r B Y
  return exactGramPairEvalLower B.nA X Y (weightBox Q X Y) B.nBase.lo f g

def pairRow (r : Row) (Q X Y : QInterval) : Option ℚ := do
  let B ← rowIntervals r
  pairRowAt r B Q X Y

def rowCellPositive (r : Row) (Q X Y : QInterval) (margin : ℚ) : Bool :=
  match pairRow r Q X Y with
  | none=>false
  | some L=>decide (margin<L)

theorem paid_actual_from_checked_cell {r : Row} {Q X Y : QInterval} {q x y w : ℝ} {margin : ℚ}
    (M : (r.m:ℝ)∈Ioo 0 1) (A0' : 0 ≤ indepWeight (r.m:ℝ))
    (HQ : Holds Q q) (HX : Holds X x) (HY : Holds Y y)
    (X0 : x∈Ioc (0:ℝ) 1) (Y0 : y∈Ioc (0:ℝ) 1) (W : w∈Icc (0:ℝ) 1)
    (Fit : w*A0 x+(1-w)*A0 y=A0 q) (H : rowCellPositive r Q X Y margin=true) :
    (margin:ℝ)<twoAtoms (indepWeight (r.m:ℝ)) sourceΓ (r.m:ℝ) trueK
      (r.tau:ℝ) trueDelta (beta/(r.m:ℝ)) (r.eta:ℝ)
      (offset r.allowance (r.m:ℝ)/(r.m:ℝ)^2) x y w := by
  have IG : Holds gammaI sourceΓ := by
    have E : sourceΓ=((0.2224:ℚ):ℝ) := by
      norm_num [sourceΓ,FranklV22YZEarlyRawTransfer.sourceS,Rat.cast_ofScientific]
    rw [E]
    exact point_ok _
  have G0 : 0≤sourceΓ := by norm_num [sourceΓ,FranklV22YZEarlyRawTransfer.sourceS]
  unfold rowCellPositive pairRow at H
  cases B : rowIntervals r with
  | none => simp [B,Option.bind] at H
  | some I =>
    simp only [B,Option.bind_some] at H
    unfold pairRowAt at H
    cases F : atomRow r I X with
    | none => simp [F,Option.bind] at H
    | some f =>
      cases G : atomRow r I Y with
      | none => simp [F,G,Option.bind] at H
      | some g =>
        simp [B,F,G,Option.bind] at H
        have P : margin<exactGramPairEvalLower I.nA X Y (weightBox Q X Y) I.nBase.lo f g :=
          H
        obtain ⟨a,b,k,d,c⟩ := rowIntervals_actual_sound r M B
        have NF := atomSiteLower_sound a IG (point_ok r.m) k (point_ok r.tau)
          d b (point_ok r.eta) HX G0 F
        have NG := atomSiteLower_sound a IG (point_ok r.m) k (point_ok r.tau)
          d b (point_ok r.eta) HY G0 G
        exact (Rat.cast_lt.mpr P).trans_le
          (exactGramPairEvalLower_sound a A0' HX HY (weightBox_sound HQ HX HY W Fit)
            X0 Y0 W NF NG c.1)


end FranklV22YZLateFastRawPaidPair
#print axioms FranklV22YZLateFastRawPaidPair.paid_actual_from_checked_cell
