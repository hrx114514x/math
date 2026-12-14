import Suite.FranklS31RowSevenSignedY
import Suite.FranklS31RowSevenCenteredWider

namespace FranklS31RowSevenSignedY
open Real Set FranklS31Directed
open FranklS31ActualSmallTail FranklS31SevenSingleton FranklS31TailNumerics
open FranklS31TwoRateWeight (rowPair pair_q_endpoint_floor)
open FranklS31OriginalDebitDifference
open FranklS31TightRowOne (z)
open FranklS31InsideFittedBand (fixedE βE centerQ mass_eval)
open FranklS31RowSevenCentered (actual_row_seven_wider_centered_hotspot)

theorem actual_full_q_strip_of_signedY (n : ℕ) {up : Bool} {a b c d : ℚ}
    {x y q : ℝ} (apos : (0:ℝ)<a) (sep : (b:ℝ)<c) (done : (d:ℝ)<1)
    (X : x∈Icc (a:ℝ) (b:ℝ)) (Y : y∈Icc (c:ℝ) (d:ℝ))
    (Q : q∈Icc (0.85248:ℝ) 0.8556)
    (HL : cover up 0.85248 a b c d n=true)
    (HH : cover up 0.8556 a b c d n=true)
    (AL : -(0.007:ℝ)≤actualPair (6:Fin 7) (0.85248:ℝ) x (if up then (c:ℝ) else (d:ℝ))-
      exactDebit 0.2900789)
    (AH : -(0.007:ℝ)≤actualPair (6:Fin 7) (0.8556:ℝ) x (if up then (c:ℝ) else (d:ℝ))-
      exactDebit 0.2900789) :
    -(0.007:ℝ)≤actualPair (6:Fin 7) q x y-exactDebit 0.2900789 := by
  have L := actual_endpoint_strip_of_signedY n apos sep done X Y HL
  have H := actual_endpoint_strip_of_signedY n apos sep done X Y HH
  norm_num [Rat.cast_ofScientific] at L H
  let Z := constR z
  have Zpos : 0<Z := by
    change 0<z.real (tailEnv 0)
    rw [mass_eval]
    norm_num
  let F (p : ℝ) := rowPair x y (constR (fixedE (6:Fin 7))) (constR βE)
    (actualSite (6:Fin 7) x) (actualSite (6:Fin 7) y) (centerQ (6:Fin 7)) (stripe (6:Fin 7)).ξ p
  have FL : (exactDebit 0.2900789-0.007)/Z≤F 0.85248 := by
    apply (div_le_iff₀ Zpos).2
    rw [mul_comm]
    change exactDebit 0.2900789-0.007≤actualPair (6:Fin 7) (0.85248:ℝ) x y
    norm_num at AL ⊢
    linarith only [L,AL]
  have FH : (exactDebit 0.2900789-0.007)/Z≤F 0.8556 := by
    apply (div_le_iff₀ Zpos).2
    rw [mul_comm]
    change exactDebit 0.2900789-0.007≤actualPair (6:Fin 7) (0.8556:ℝ) x y
    norm_num at AH ⊢
    linarith only [H,AH]
  have hxy := X.2.trans_lt (sep.trans_le Y.1)
  have xI : x∈Ioc (0:ℝ) 1 := ⟨apos.trans_le X.1,hxy.le.trans (Y.2.trans done.le)⟩
  have yI : y∈Ioc (0:ℝ) 1 := ⟨xI.1.trans hxy,Y.2.trans done.le⟩
  have B := pair_q_endpoint_floor xI yI hxy (by norm_num [Set.mem_Ioc])
    (by norm_num [Set.mem_Ioc]) Q FL FH
  have G := (div_le_iff₀ Zpos).1 B
  rw [mul_comm] at G
  change exactDebit 0.2900789-0.007≤actualPair (6:Fin 7) q x y at G
  linarith only [G]

end FranklS31RowSevenSignedY
#print axioms FranklS31RowSevenSignedY.actual_full_q_strip_of_signedY
