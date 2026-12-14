import Suite.FranklV22YZLateTwoRootPrice
import Suite.FranklV22YZEarlyActualJet

namespace FranklV22YZLateOuterPriceBoxes
open Real Set
open FranklV22YZIntervals
open FranklV22YZLateTwoRootPrice
open FranklV22YZEarlyActualJet (posH)
def sqrtScale : ℚ := 2^104
def sqrtCandidate (a : ℚ) : ℚ :=
  (Nat.sqrt ((Int.toNat (Rat.floor (a*sqrtScale^2)))) : ℚ)/sqrtScale

def sqrtLower (a : ℚ) : ℚ :=
  let w := sqrtCandidate a
  if 0≤w ∧ w^2≤a then w else 0

def sqrtUpper (a : ℚ) : Option ℚ :=
  let w := sqrtCandidate a+1/sqrtScale
  if 0≤w ∧ a≤w^2 then some w else none

theorem sqrtLower_sound (a : ℚ) : (sqrtLower a:ℝ)≤sqrt (a:ℝ) := by
  unfold sqrtLower
  dsimp only
  split
  · next H =>
    apply (le_sqrt (Rat.cast_nonneg.mpr H.1) (le_trans (sq_nonneg _)
      (show ((sqrtCandidate a:ℚ):ℝ)^2≤(a:ℝ) by exact_mod_cast H.2))).2
    exact_mod_cast H.2
  · simp [sqrt_nonneg]

theorem sqrtUpper_sound {a w : ℚ} (H : sqrtUpper a=some w) :
    sqrt (a:ℝ)≤(w:ℝ) := by
  unfold sqrtUpper at H
  dsimp only at H
  split at H
  · next B =>
    have E := Option.some.inj H
    refine (sqrt_le_iff).2 ⟨?_,?_⟩
    · exact_mod_cast (E ▸ B.1 : 0≤w)
    · exact_mod_cast (E ▸ B.2 : a≤w^2)
  · contradiction

theorem price_directed_mono {U U' D D' a a' : ℝ}
    (U0 : 0<U) (a0 : 0<a) (a'0 : 0<a') (UU : U≤U') (DD : D'≤D) (aa : a'≤a) :
    price U' D' a'≤price U D a := by
  obtain ⟨d,hd,h⟩ := price_attained U0 a0 (D:=D)
  rw [←h]
  exact (price_lower (U0.trans_le UU) a'0 hd.1 (hd.2.trans UU)).trans
    (add_le_add (mul_le_mul_of_nonneg_left DD hd.1.le)
      (div_le_div_of_nonneg_right (pow_le_pow_left₀ a'0.le aa _) hd.1.le))

def pricePointLower (U D a : ℚ) : ℚ :=
  if 0<D ∧ a^2≤U^2*D then 2*a*sqrtLower D else U*D+a^2/U

theorem pricePointLower_sound {U D a : ℚ} (U0 : 0<U) (a0 : 0<a) :
    (pricePointLower U D a:ℝ)≤price (U:ℝ) (D:ℝ) (a:ℝ) := by
  have u : 0<(U:ℝ) := by exact_mod_cast U0
  have ap : 0<(a:ℝ) := by exact_mod_cast a0
  have V : (0<D ∧ a^2≤U^2*D) ↔
      (0<(D:ℝ) ∧ (a:ℝ)≤(U:ℝ)*sqrt (D:ℝ)) := by
    constructor
    · rintro ⟨d,J⟩
      have dp : 0<(D:ℝ) := by exact_mod_cast d
      refine ⟨dp,?_⟩
      by_contra! H
      have K := pow_lt_pow_left₀ H (mul_nonneg u.le (sqrt_nonneg _)) (by decide : (2:ℕ)≠0)
      rw [mul_pow,sq_sqrt dp.le] at K
      exact (not_lt_of_ge (by exact_mod_cast J)) K
    · rintro ⟨d,J⟩
      refine ⟨by exact_mod_cast d,?_⟩
      have K := pow_le_pow_left₀ ap.le J 2
      rw [mul_pow,sq_sqrt d.le] at K
      exact_mod_cast K
  unfold pricePointLower price
  by_cases H : 0<D ∧ a^2≤U^2*D
  · rw [if_pos H,if_pos (V.mp H)]
    push_cast
    exact mul_le_mul_of_nonneg_left (sqrtLower_sound D) (by positivity)
  · rw [if_neg H,if_neg (mt V.mpr H)]
    push_cast
    rfl

def priceBoxLower (U D a : QInterval) : Option ℚ :=
  if 0<U.hi ∧ 0<a.lo then some (pricePointLower U.hi D.lo a.lo) else none

theorem priceBoxLower_sound {U D a : QInterval} {u d t : ℝ} {l : ℚ}
    (HU : Holds U u) (HD : Holds D d) (HA : Holds a t) (u0 : 0<u)
    (H : priceBoxLower U D a=some l) :
    (l:ℝ)≤price u d t := by
  unfold priceBoxLower at H
  split at H
  · next B =>
    rw [←Option.some.inj H]
    exact (pricePointLower_sound B.1 B.2).trans (price_directed_mono u0 (posH HA B.2)
      (Rat.cast_pos.mpr B.2) HU.2 HD.1 HA.1)
  · contradiction

end FranklV22YZLateOuterPriceBoxes
#print axioms FranklV22YZLateOuterPriceBoxes.priceBoxLower_sound
