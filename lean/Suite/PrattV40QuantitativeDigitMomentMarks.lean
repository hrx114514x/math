import Suite.PrattV40QuantitativeRealCenteredNatMoments
import Suite.PrattV40QuantitativePrimeFrequencyGrid

namespace QuantitativePratt
open Classical
open scoped BigOperators
noncomputable section

theorem source_zmod_finEquiv_natCast (p : ℕ) [NeZero p] (x : Fin p) :
    ZMod.finEquiv p x = (x.val:ZMod p) := by
  have h : (ZMod.finEquiv p x).val = x.val := by
    cases p with
    | zero => exact (NeZero.ne 0 rfl).elim
    | succ n => rfl
  rw [← h,ZMod.natCast_zmod_val]

def sourceSingleMarkZMod {Ω : Type*} (W : Finset Ω) (p : ℕ) [NeZero p]
    (ρ : Ω → ℝ) (C : Ω → ℕ) : Finset (ZMod p) :=
  Finset.univ.filter (fun x => (1:ℝ)/(4*p) <
    ‖weightedCenteredSingle W p (fun t => (ρ t:ℂ)) (fun t => (C t:ZMod p)) x‖)

def sourcePairMarkZMod {Ω : Type*} (W : Finset Ω) (p q : ℕ) [NeZero p] [NeZero q]
    (ρ : Ω → ℝ) (C D : Ω → ℕ) : Finset (ZMod p × ZMod q) :=
  Finset.univ.filter (fun x => (1:ℝ)/((p:ℝ)*q) <
    ‖weightedCenteredCross W p q (fun t => (ρ t:ℂ)) (fun t => (C t:ZMod p))
      (fun t => (D t:ZMod q)) x.1 x.2‖)

def sourceSingleMarkDigits {Ω : Type*} (W : Finset Ω) (p : ℕ) [NeZero p]
    (ρ : Ω → ℝ) (C : Ω → ℕ) : Finset (Fin p) :=
  (sourceSingleMarkZMod W p ρ C).map (ZMod.finEquiv p).symm.toEquiv.toEmbedding

def sourcePairMarkDigits {Ω : Type*} (W : Finset Ω) (p q : ℕ) [NeZero p] [NeZero q]
    (ρ : Ω → ℝ) (C D : Ω → ℕ) : Finset (Fin p × Fin q) :=
  (sourcePairMarkZMod W p q ρ C D).map (Equiv.prodCongr
    (ZMod.finEquiv p).symm.toEquiv (ZMod.finEquiv q).symm.toEquiv).toEmbedding

theorem sourceSingleMarkDigits_card {Ω : Type*} (W : Finset Ω) (p : ℕ) [NeZero p]
    (ρ : Ω → ℝ) (C : Ω → ℕ) :
    (sourceSingleMarkDigits W p ρ C).card = (sourceSingleMarkZMod W p ρ C).card := Finset.card_map _

theorem sourcePairMarkDigits_card {Ω : Type*} (W : Finset Ω) (p q : ℕ) [NeZero p] [NeZero q]
    (ρ : Ω → ℝ) (C D : Ω → ℕ) :
    (sourcePairMarkDigits W p q ρ C D).card = (sourcePairMarkZMod W p q ρ C D).card := Finset.card_map _

theorem sourceSingleMarkDigits_mem {Ω : Type*} (W : Finset Ω) (p : ℕ) [NeZero p]
    (ρ : Ω → ℝ) (C : Ω → ℕ) (x : Fin p) :
    x ∈ sourceSingleMarkDigits W p ρ C ↔
      (1:ℝ)/(4*p) < |(∑ t ∈ W,ρ t*natResidueHit p x.val (C t)) -
        (∑ t ∈ W,ρ t)*(1/(p:ℝ))| := by
  have h : x ∈ sourceSingleMarkDigits W p ρ C ↔
      ZMod.finEquiv p x ∈ sourceSingleMarkZMod W p ρ C := by
    simp [sourceSingleMarkDigits]
  rw [h,sourceSingleMarkZMod]
  simp only [Finset.mem_filter,Finset.mem_univ,true_and,source_zmod_finEquiv_natCast,
    centered_nat_real_single_identity,Complex.norm_real,Real.norm_eq_abs]

theorem sourcePairMarkDigits_mem {Ω : Type*} (W : Finset Ω) (p q : ℕ) [NeZero p] [NeZero q]
    (ρ : Ω → ℝ) (C D : Ω → ℕ) (x : Fin p) (y : Fin q) :
    (x,y) ∈ sourcePairMarkDigits W p q ρ C D ↔ (1:ℝ)/((p:ℝ)*q) <
      |(∑ t ∈ W, ρ t*natResidueHit p x.val (C t)*natResidueHit q y.val (D t)) -
        (1/(q:ℝ))*(∑ t ∈ W, ρ t*natResidueHit p x.val (C t)) -
        (1/(p:ℝ))*(∑ t ∈ W, ρ t*natResidueHit q y.val (D t)) +
        (∑ t ∈ W, ρ t)*(1/(p:ℝ))*(1/(q:ℝ))| := by
  have h : (x,y) ∈ sourcePairMarkDigits W p q ρ C D ↔
      (ZMod.finEquiv p x,ZMod.finEquiv q y) ∈ sourcePairMarkZMod W p q ρ C D := by
    simp [sourcePairMarkDigits]
  rw [h,sourcePairMarkZMod]
  simp only [Finset.mem_filter,Finset.mem_univ,true_and,source_zmod_finEquiv_natCast,
    centered_nat_real_pair_identity,Complex.norm_real,Real.norm_eq_abs]

#print axioms sourceSingleMarkDigits_mem
#print axioms sourcePairMarkDigits_mem
end
end QuantitativePratt
