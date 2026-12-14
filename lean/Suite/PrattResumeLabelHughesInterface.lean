import Suite.Pratt
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Fintype.BigOperators

namespace Pratt
open Filter
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 1600000

/-- Mathlib's same defining formula for von Mangoldt, whose dedicated
    module need not be imported by this boundary interface. -/
def prattLabelVonMangoldt (n : ℕ) : ℝ :=
  if IsPrimePow n then Real.log (n.minFac:ℝ) else 0

/-- The actual Cramér product at real cutoff w, including the vanishing
    factor when a sieving prime divides n. -/
def prattLabelCramer (w : ℝ) (n : ℕ) : ℝ :=
  ∏ p∈(Finset.range (⌊w⌋₊+1)).filter Nat.Prime,
    if p∣n then 0 else (p:ℝ)/((p:ℝ)-1)

/-- The ith exponential band with source index shifted by one. -/
def prattLabelBandStart (C κ U : ℝ) (i : ℕ) : ℝ := (8*C)^i*U^κ

def prattLabelBand (C κ U : ℝ) (i : ℕ) : Finset ℕ :=
  let u := prattLabelBandStart C κ U i
  (Finset.range (⌊Real.exp (C*u)⌋₊+1)).filter (fun p=>p.Prime ∧ Real.exp u<(p:ℝ))

def prattLabelBandProducts (C κ U : ℝ) (T : Finset ℕ) : Finset ℕ :=
  (Finset.univ : Finset (∀ i : {i // i∈T},{p // p∈prattLabelBand C κ U i.val})).image
    (fun f=>∏ i,(f i).val)

def prattLabelCofactorError (C κ : ℝ) (X : ℕ) (T : Finset ℕ) (w : ℝ) : ℝ :=
  ∑ h∈Finset.Icc 1 (2*X),
    |(∑ a∈((prattLabelBandProducts C κ (Real.log (X:ℝ)) T).filter
      (fun a=>X < a*h+1 ∧ a*h+1≤2*X)),
      (prattLabelVonMangoldt (a*h+1) - prattLabelCramer w (a*h+1)))|

/-- External statement, not an axiom or a locally proved estimate:
    the prime half of Hughes, arXiv:2612.15815v1, Theorem 12,
    specialized to ν=-1 and ξ=1, with the standard-start bands. -/
def PrattHughesCofactorPrime : Prop :=
  ∀ C θ κ E : ℝ,2≤C → 0<θ → θ<1/2 → 0<κ →
    κ < min θ ((1-2*θ)/3) → 0<E →
    ∃ k : ℕ, 1≤k ∧ ∃ B K : ℝ,0≤B ∧ 0<K ∧
    ∀ᶠ X : ℕ in atTop, let U := Real.log (X:ℝ)
      ∀ T : Finset ℕ, T.card=k →
       (∀ i∈T,C*prattLabelBandStart C κ U i≤U^θ) →
       ∀ w : ℝ, U^B≤w → w≤Real.exp (U^(1-κ)) →
       prattLabelCofactorError C κ X T w≤K*(X:ℝ)*U^(-E)

/-- The exact cofactor premise H retained by labels.tex, allowing a
    prescribed lower bound B₀ on the logarithmic sieve exponent. -/
def PrattLabelsExternalH : Prop :=
  ∀ C θ κ E B₀ : ℝ,2≤C → 0<θ → θ<1/2 → 0<κ →
    κ < min θ ((1-2*θ)/3) → 0<E →
    ∃ k : ℕ, 1≤k ∧ ∃ B K : ℝ,B₀≤B ∧ 0<K ∧
    ∀ᶠ X : ℕ in atTop, let U := Real.log (X:ℝ)
      ∀ T : Finset ℕ, T.card=k →
       (∀ i∈T,C*prattLabelBandStart C κ U i≤U^θ) →
       prattLabelCofactorError C κ X T (U^B)≤K*(X:ℝ)*U^(-E)

/-- Checked interface restriction, not a proof of Hughes's estimate. -/
theorem pratt_labels_H_from_Hughes (H : PrattHughesCofactorPrime) : PrattLabelsExternalH := by
  intro C θ κ E B₀ hC hθ hθ' hκ hκ' hE
  obtain ⟨k,hk,B,K,hB,hK,HB⟩:=H C θ κ E hC hθ hθ' hκ hκ' hE
  let B' := max B B₀
  have hB' : 0≤B' := hB.trans (le_max_left _ _)
  have hs : 0<1-κ := by
    have H := hκ'.trans_le (min_le_left _ _)
    linarith
  have hNat : Tendsto (fun X : ℕ=>(X:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hLog := Real.tendsto_log_atTop.comp hNat
  have hPow := ((isLittleO_log_rpow_rpow_atTop (s:=1-κ) 1 hs).bound
    (show 0<1/(B'+1) by positivity))
  refine ⟨k,hk,B',K,le_max_right _ _,hK,?_⟩
  filter_upwards [HB,hLog.eventually (eventually_ge_atTop (1:ℝ)),hLog.eventually hPow]
    with X HX hX HP
  let U := Real.log (X:ℝ)
  have hUp : 0<U := zero_lt_one.trans_le hX
  have hLogU : 0≤Real.log U := Real.log_nonneg hX
  change ‖Real.log U ^ (1:ℝ)‖ ≤ (1/(B'+1))*‖U^(1-κ)‖ at HP
  rw [Real.rpow_one,Real.norm_of_nonneg hLogU,Real.norm_of_nonneg (Real.rpow_nonneg hUp.le _)] at HP
  have Hq := (le_div_iff₀ (show 0<B'+1 by positivity)).mp (by simpa only [one_div,one_mul,mul_comm,div_eq_mul_inv] using HP :
    Real.log U≤U^(1-κ)/(B'+1))
  have hUpper : U^B'≤Real.exp (U^(1-κ)) := by
    rw [Real.rpow_def_of_pos hUp]
    apply Real.exp_le_exp.mpr
    nlinarith only [Hq,hLogU]
  exact fun T hT hT' => HX T hT hT' (U^B')
    (Real.rpow_le_rpow_of_exponent_le hX (le_max_left _ _)) hUpper

#print axioms pratt_labels_H_from_Hughes
end
end Pratt
