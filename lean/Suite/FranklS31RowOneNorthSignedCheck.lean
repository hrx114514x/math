import Suite.FranklS31RowOneNorthMonotonic

namespace FranklS31RowOneNorthMonotonic
open Set FranklS31Directed FranklS31CenteredBox FranklS31RowOneOuterBox
open FranklS31ActualSmallTail FranklS31OriginalDebitDifference
open FranklS31TwoRateWeight FranklS31SevenSingleton
open FranklS31InsideFittedBand (fixedE βE centerQ mass_eval)
open FranklS31TightRowOne (z)

def signedYCheck (p a b c d : ℚ) : Bool :=
  let e := boxRegion p a b c d
  let lo := lowBranch.intervalFast e
  let hi := highBranch.intervalFast e
  let dy := DY.intervalFast e
  lo.1 && hi.1 && dy.1 &&
    decide (0 < lo.2.lo ∧ 0 < hi.2.lo ∧ 0 ≤ dy.2.lo)

private theorem signed_env (p : ℚ) {a b c d : ℚ} {x y : ℝ}
    (hx : x∈Icc (a:ℝ) (b:ℝ)) (hy : y∈Icc (c:ℝ) (d:ℝ)) :
    ∀ i,(boxRegion p a b c d i).Holds (outerEnv p x y i) := by
  intro i
  rcases i with _|i
  · exact holds_point p
  rcases i with _|i
  · exact hx
  rcases i with _|i
  · exact hy
  · change (Box.point (0:ℚ)).Holds (0:ℝ)
    simpa only [Rat.cast_zero] using holds_point (0:ℚ)

theorem row1_signedYCheck_endpoint {p a b c d : ℚ} {x y : ℝ}
    (apos : (0:ℝ) < a) (sep : (b:ℝ) < c) (done : (d:ℝ) < 1)
    (hx : x ∈ Icc (a:ℝ) (b:ℝ)) (hy : y ∈ Icc (c:ℝ) (d:ℝ))
    (ok : signedYCheck p a b c d = true) :
    actualPair 0 (p:ℝ) x (c:ℝ) ≤ actualPair 0 (p:ℝ) x y := by
  simp only [signedYCheck,Bool.and_eq_true,decide_eq_true_eq] at ok
  rcases ok with ⟨⟨⟨OL,OH⟩,OD⟩,HL,HH,HD⟩
  apply row1_signed_actual_endpoint p (apos.trans_le hx.1) (hx.2.trans_lt sep) done hy
  · intro t ht
    have h := intervalFast_sound lowBranch _ _ (signed_env p hx ht) OL
    exact (by exact_mod_cast HL : (0:ℝ)<_).trans_le h.1
  · intro t ht
    have h := intervalFast_sound highBranch _ _ (signed_env p hx ht) OH
    exact (by exact_mod_cast HH : (0:ℝ)<_).trans_le h.1
  · intro t ht
    have h := intervalFast_sound DY _ _ (signed_env p hx ht) OD
    exact (by exact_mod_cast HD : (0:ℝ)≤_).trans h.1

theorem row1_signedYCheck_full_q_net {a b c d : ℚ} {x y q : ℝ}
    (apos : (0:ℝ) < a) (sep : (b:ℝ) < c) (done : (d:ℝ) < 1)
    (hx : x ∈ Icc (a:ℝ) (b:ℝ)) (hy : y ∈ Icc (c:ℝ) (d:ℝ))
    (hq : q ∈ Icc (0.85248:ℝ) 0.8556)
    (hL : signedYCheck 0.85248 a b c d = true)
    (hR : signedYCheck 0.8556 a b c d = true)
    (anchor : ∀ p ∈ Icc (0.85248:ℝ) 0.8556,
      -(0.0018:ℝ) ≤ actualPair 0 p x (c:ℝ) - exactDebit 0.1329314) :
    -(0.0018:ℝ) ≤ actualPair 0 q x y - exactDebit 0.1329314 := by
  have ML := row1_signedYCheck_endpoint apos sep done hx hy hL
  have MR := row1_signedYCheck_endpoint apos sep done hx hy hR
  norm_num at ML MR
  have ML' := anchor 0.85248 (by constructor <;> norm_num)
  have MR' := anchor 0.8556 (by constructor <;> norm_num)
  let Z := constR z
  have hz : 0<Z := by change 0<z.real (FranklS31TailNumerics.tailEnv 0); rw [mass_eval]; norm_num
  let C₁ := constR (fixedE (0:Fin 7))
  let β := constR βE
  let sx := actualSite 0 x
  let sy := actualSite 0 y
  let fc : ℝ := centerQ (0:Fin 7)
  let ξ : ℝ := (stripe (0:Fin 7)).ξ
  let target := exactDebit (0.1329314:ℝ) - (0.0018:ℝ)
  have floorAt (p : ℝ) (hp : target ≤ actualPair 0 p x y) :
      target/Z ≤ rowPair x y C₁ β sx sy fc ξ p := by
    apply (div_le_iff₀ hz).2
    change target≤Z*rowPair x y C₁ β sx sy fc ξ p at hp
    linarith only [hp]
  have xyp : x<y := hx.2.trans_lt (sep.trans_le hy.1)
  have xI : x∈Ioc (0:ℝ) 1 := ⟨apos.trans_le hx.1,xyp.le.trans (hy.2.trans done.le)⟩
  have yI : y∈Ioc (0:ℝ) 1 := ⟨xI.1.trans xyp,hy.2.trans done.le⟩
  have LL := floorAt 0.85248 (by dsimp [target]; linarith only [ML,ML'])
  have RR := floorAt 0.8556 (by dsimp [target]; linarith only [MR,MR'])
  have LB := pair_q_endpoint_floor xI yI xyp (by constructor <;> norm_num)
    (by constructor <;> norm_num) hq LL RR
  have h := (div_le_iff₀ hz).1 LB
  rw [mul_comm] at h
  change _ ≤ Z*rowPair x y C₁ β sx sy fc ξ q - _
  dsimp [target] at h
  linarith only [h]

end FranklS31RowOneNorthMonotonic
#print axioms FranklS31RowOneNorthMonotonic.row1_signedYCheck_full_q_net
