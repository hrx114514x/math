import Suite.PrattV14SortedPaddedPrimes
import Suite.PrattV14DenominatorPaddedEncoding
import Suite.PrattV14PrimeReciprocalCutoff
import Mathlib.Logic.Equiv.Fin.Basic

namespace Pratt
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 900000

/-- Exact weighted sum over the genuine tuples of squarefree
    denominators. Small prime products are bounded integers, and each
    large prime enters the pattern by its sorted slot, padded by 1. -/
theorem actualConductor_pattern_mass (t K L H Z : ℕ) (S : Finset (Fin t→ℕ))
    (D : (Fin t→ℕ)→ℕ) (hD : ∀ f∈S,0<D f)
    (hS : ∀ f∈S,∀ j, Squarefree (f j) ∧ f j≤Z ∧ f j∣D f ∧
      (conductorLargeFactors L (f j)).card≤K ∧
      (∏ p∈conductorSmallFactors L (f j),p)≤H) :
    (∑ f∈S,1/(D f:ℝ)) ≤
      ((H+1:ℕ):ℝ)^t *((t*K:ℕ):ℝ)^(t*K)*
        (2+∑ p∈cutoffPrimes Z,1/(p:ℝ))^(t*K) := by
  classical
  let P := insert 1 (cutoffPrimes Z)
  let small (f : Fin t→ℕ) (j : Fin t) : Fin (H+1) :=
    ⟨min (∏ p∈conductorSmallFactors L (f j),p) H,
      Nat.lt_succ_of_le (min_le_right _ _)⟩
  let c (i : Fin (t*K)) : Fin t × Fin K := finProdFinEquiv.symm i
  let slot (f : Fin t→ℕ) (i : Fin (t*K)) :=
    factorSlot (conductorLargeFactors L (f (c i).1)) (c i).2.val
  let large (f : Fin t→ℕ) (i : Fin (t*K)) : ↥P :=
    if h : slot f i∈P then ⟨slot f i,h⟩ else ⟨1,Finset.mem_insert_self _ _⟩
  have h1 : 1∉cutoffPrimes Z := by
    intro h
    exact Nat.not_prime_one (Finset.mem_filter.mp h).2
  have hP (p : ℕ) (hp : p∈P) : p=1 ∨ p.Prime := by
    rcases Finset.mem_insert.mp hp with hp' | hp'
    · exact Or.inl hp'
    · exact Or.inr (Finset.mem_filter.mp hp').2
  have hv (f : Fin t→ℕ) (hf : f∈S) (i : Fin (t*K)) : (large f i).val=slot f i := by
    have h : slot f i∈P := by
      rcases factorSlot_mem_or_one (conductorLargeFactors L (f (c i).1)) (c i).2.val with h | h
      · apply Finset.mem_insert_of_mem
        have hp : slot f i∈(f (c i).1).primeFactors := (Finset.mem_filter.mp h).1
        refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le ?_),
          Nat.prime_of_mem_primeFactors hp⟩
        exact (Nat.le_of_dvd (Nat.pos_of_ne_zero (hS f hf (c i).1).1.ne_zero)
          (Nat.dvd_of_mem_primeFactors hp)).trans (hS f hf (c i).1).2.1
      · change slot f i=1 at h
        rw [h]
        exact Finset.mem_insert_self _ _
    unfold large
    rw [dif_pos h]
  have hs (f : Fin t→ℕ) (hf : f∈S) (j : Fin t) :
      (small f j).val=∏ p∈conductorSmallFactors L (f j),p :=
    min_eq_left (hS f hf j).2.2.2.2
  have hinj : Set.InjOn (fun f=>(small f,large f)) (↑S : Set (Fin t→ℕ)) := by
    intro f hf g hg Hfg
    have hsf : small f=small g := congrArg Prod.fst Hfg
    have hlf : large f=large g := congrArg Prod.snd Hfg
    funext j
    have Hsmall : (∏ p∈conductorSmallFactors L (f j),p) =
        ∏ p∈conductorSmallFactors L (g j),p := by
      rw [← hs f hf j,← hs g hg j,congrFun hsf j]
    have Hlarge : conductorLargeFactors L (f j)=conductorLargeFactors L (g j) := by
      apply factorSlot_reconstruct _ _ K (hS f hf j).2.2.2.1 (hS g hg j).2.2.2.1
        (conductorLargeFactors_no_one _ _) (conductorLargeFactors_no_one _ _)
      intro k
      let i : Fin (t*K) := finProdFinEquiv (j,k)
      have HC : c i=(j,k) := finProdFinEquiv.symm_apply_apply _
      have H := congrArg Subtype.val (congrFun hlf i)
      rw [hv f hf,hv g hg] at H
      unfold slot at H
      rw [HC] at H
      exact H
    rw [← conductor_factor_split L (f j) (hS f hf j).1,
      ← conductor_factor_split L (g j) (hS g hg j).1,Hsmall,Hlarge]
  have hdiv (f : Fin t→ℕ) (hf : f∈S) (i : Fin (t*K)) : (large f i).val∣D f := by
    rw [hv f hf]
    rcases factorSlot_mem_or_one (conductorLargeFactors L (f (c i).1)) (c i).2.val with h | h
    · have hp : slot f i∈(f (c i).1).primeFactors := (Finset.mem_filter.mp h).1
      exact (Nat.dvd_of_mem_primeFactors hp).trans (hS f hf (c i).1).2.2.1
    · change slot f i=1 at h
      rw [h]
      exact one_dvd _
  have HF := conductor_reciprocal_sum_of_padded_encoding S P hP small large D hinj hD hdiv
  have Hsum : (∑ p∈P,1/(p:ℝ)) = 1+∑ p∈cutoffPrimes Z,1/(p:ℝ) := by
    unfold P
    rw [Finset.sum_insert h1]
    norm_num
  rw [Hsum,Fintype.card_fin,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,Nat.cast_pow] at HF
  convert HF using 2 <;> ring

#print axioms actualConductor_pattern_mass
end
end Pratt
