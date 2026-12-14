import Suite.FKSGroupCapacityGainPlane
import Suite.FKSGroupCapacityImprovement

namespace FKS
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
variable {V E U P : Type}
  [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]
  [DecidableEq U] [Fintype U] [DecidableEq P] [Fintype P]

def noPlaneGainCoefficient (ω : ℝ) (ed : E→Finset V) (x : E→ℝ) (e : E) : ℝ := open Classical in
  discount (ed e).card * (if 2≤(ed e).card ∧ ¬HasPositiveLiteralPlane ed x e
    then 1+ω/((ed e).card:ℝ)^3 else 1)

theorem noPlaneGainCoefficient_bounds (ω : ℝ) (h0 : 0≤ω) (h1 : ω≤1)
    (ed : E→Finset V) (x : E→ℝ) (e : E) (he : (ed e).Nonempty) :
    0≤noPlaneGainCoefficient ω ed x e ∧ noPlaneGainCoefficient ω ed x e≤1 := by
  classical
  let k := (ed e).card
  have hk : 1≤k := he.card_pos
  have hD : 0≤discount k := (div_pos one_pos (rankFactor_pos hk)).le
  unfold noPlaneGainCoefficient
  by_cases hK : 2≤k
  · have hD' : discount k≤(2:ℝ)/3 := discount_nonsingleton_le_two_thirds k hK
    have hk8 : (8:ℝ)≤(k:ℝ)^3 := by
      have HN : 2^3≤k^3 := Nat.pow_le_pow_left hK 3
      exact_mod_cast HN
    have Hpow : 0<(k:ℝ)^3 := lt_of_lt_of_le (by norm_num) hk8
    have hR : 0≤ω/(k:ℝ)^3 := div_nonneg h0 Hpow.le
    have hR' : ω/(k:ℝ)^3≤1/8 := by
      apply (div_le_iff₀ Hpow).mpr
      have H := mul_le_mul_of_nonneg_left hk8 (by norm_num : (0:ℝ)≤1/8)
      norm_num at H
      exact h1.trans H
    change 0≤discount k*(if _ then 1+ω/(k:ℝ)^3 else 1) ∧ _
    split
    · have HB : discount k*(1+ω/(k:ℝ)^3)≤(2/3:ℝ)*(9/8) :=
        mul_le_mul hD' (by linarith only [hR']) (by linarith only [hR]) (by norm_num)
      exact ⟨mul_nonneg hD (by linarith only [hR]),HB.trans (by norm_num)⟩
    · rw [mul_one]
      exact ⟨hD,hD'.trans (by norm_num)⟩
  · have hk1 : k=1 := by omega
    simp [show (ed e).card=1 from hk1,discount,rankFactor]

theorem noPlaneGainCoefficient_rank_one (ω : ℝ) (ed : E→Finset V) (x : E→ℝ) (e : E)
    (H : (ed e).card=1) : noPlaneGainCoefficient ω ed x e=1 := by
  simp [noPlaneGainCoefficient,H,discount,rankFactor]

theorem CloneRefinement.noPlaneGainCoefficient_mono
    {ed : E→Finset V} {cap : V→ℕ} {x : E→ℝ}
    (C : CloneRefinement ed cap x U P) (ω : ℝ) (hω : 0≤ω)
    (p : P) (he : (ed (C.origin p)).Nonempty) :
    noPlaneGainCoefficient ω ed x (C.origin p)≤noPlaneGainCoefficient ω C.cloned C.weight p := by
  classical
  have hD : 0≤discount (ed (C.origin p)).card :=
    (div_pos one_pos (rankFactor_pos he.card_pos)).le
  have hR : 0≤ω/((ed (C.origin p)).card:ℝ)^3 := by positivity
  unfold noPlaneGainCoefficient
  rw [C.origin_rank]
  apply mul_le_mul_of_nonneg_left _ hD
  by_cases H : 2≤(ed (C.origin p)).card ∧ ¬HasPositiveLiteralPlane ed x (C.origin p)
  · rw [if_pos H,if_pos ⟨H.1,C.no_literal_plane_lifts p H.2⟩]
  · rw [if_neg H]
    split <;> linarith only [hR]

/-- A unit-capacity no-plane guarantee in the form assumed by the
capacity transfer below. It need not be exact; later thinning is valid. -/
def UnitNoPlaneGain (ω : ℝ) : Prop :=
  ∀ (U P : Type) [DecidableEq U] [Fintype U] [DecidableEq P] [Fintype P],
    ∀ (ed : P→Finset U) (x : P→ℝ),
      (∀ e,(ed e).Nonempty) → Feasible ed x →
        ∃ p : Finset P→ℝ,Law ed p ∧
          ∀ e,noPlaneGainCoefficient ω ed x e*x e≤marginal p e

#print axioms CloneRefinement.noPlaneGainCoefficient_mono
end
end FKS
