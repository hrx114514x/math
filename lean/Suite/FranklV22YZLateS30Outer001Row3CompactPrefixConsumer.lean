import Suite.FranklV22YZLateS30Outer001Row3CompactPrefix
import Suite.FranklV22YZLateS30CancelledPairCover

namespace FranklV22YZLateS30Outer001Row3CompactPrefixConsumer
open Set FranklV22YZIntervals
open FranklV22YZLateOuterRowCoefficients (Row)
open FranklV22YZLateS30Outer001TileParameters
open FranklV22YZLateS30Outer001Row3CompactPrefix
open FranklV22YZLateS30CancelledPairCover (check check_sound)
open FranklV22YZLateS30Outer001DirectedAffine (cutoffQ)
open FranklV22YZLateFastHybridCompactCover (genuinePaidPair)
open FranklV22YZEarlyTangent (A0)

theorem original_row3_prefix_compact_per_tile (i : ℕ) (H : i < 20) :
    ∃ r : Row, build (tileAt row3 i) row3.forced row3.factor row3.fee=some r ∧
      check r (tileAt row3 i) 0.001 15=true := by
  have C := List.all_eq_true.mp original_row3_prefix_compact_checks i (List.mem_range.mpr H)
  dsimp only [tilePass] at C
  cases Hr : build (tileAt row3 i) row3.forced row3.factor row3.fee with
  | none => simp [Hr] at C
  | some r => exact ⟨r,rfl,by simpa only [Hr] using C⟩

theorem original_prefix_compact_actual {r : Row} {i : ℕ} {q x y w : ℝ}
    (HI : i < 20) (HR : build (tileAt row3 i) row3.forced row3.factor row3.fee=some r)
    (HQ : Holds (tileAt row3 i) q)
    (Q0 : q∈Ioc (0:ℝ) 1) (X0 : x∈Ioc (0:ℝ) 1) (Y0 : y∈Ioc (0:ℝ) 1)
    (XY : x≤y) (CX : (cutoffQ:ℝ)≤x) (W : w∈Icc (0:ℝ) 1)
    (FIT : w*A0 x+(1-w)*A0 y=A0 q) :
    0<genuinePaidPair r x y w := by
  obtain ⟨r',E,C⟩ := original_row3_prefix_compact_per_tile i HI
  have S : r'=r := Option.some.inj (E.symm.trans HR)
  subst r'
  exact (by norm_num : (0:ℝ)<((0.001:ℚ):ℝ)).trans
    (check_sound 15 HQ Q0 X0 Y0 XY CX W FIT C)

end FranklV22YZLateS30Outer001Row3CompactPrefixConsumer
#print axioms FranklV22YZLateS30Outer001Row3CompactPrefixConsumer.original_prefix_compact_actual
