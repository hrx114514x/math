import Suite.PrattResumeIteratesSeedChoiceSuccess
import Suite.PrattResumeIteratesFactorBandPrime

namespace Pratt
open scoped BigOperators
open Classical
noncomputable section
set_option maxHeartbeats 4000000

/-- Source base at one link: the raw small-modulus AP error budget
and the literal every-Jth ordered strip give a lower count of genuine
depth-one successes. No distribution of successful labels is assumed. -/
theorem pratt_seed_base_one_from_BV
    (X N D : ℕ) (e : PrattIteratesSeedChoice)
    (hX : 2*N≤X) (hd : 2≤e.modulus) (hD : e.modulus≤D)
    (hJ : 0<e.stripes) (hr : e.stripe<e.stripes) :
    ((prattSeedPrimeDyad N).card:ℝ)/((e.modulus:ℝ)*(e.stripes:ℝ)) -
        prattSeedBVBudget N D/(e.stripes:ℝ)-1 ≤
      ((((prattSeedPrimeDyad N).filter
        (fun q=>PrattIteratesSeedAt X e 1 q)).card):ℝ) := by
  let S := prattLiteralProgressionPrimeSet X e.modulus
  let F := prattLiteralProgressionStripeRadius S N (2*N) e.stripes e.stripe
  let Q := (prattSeedPrimeDyad N).filter (fun q=>PrattIteratesSeedAt X e 1 q)
  have hIdx (i : Fin S.card) (hi : i∈F) :
      S.orderEmbOfFin rfl i∈Q := by
    obtain ⟨_,hLo,hHi,hR⟩ := Finset.mem_filter.mp hi
    have hp : S.orderEmbOfFin rfl i∈S := S.orderEmbOfFin_mem rfl i
    have hpP : (S.orderEmbOfFin rfl i).Prime := (Finset.mem_filter.mp hp).2.1
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_Ioc.mpr ⟨hLo,hHi⟩,hpP⟩,⟨i,hR,PrimeChain.empty _⟩⟩
  have hFS : ((F.card:ℕ):ℝ)≤(Q.card:ℝ) := by
    apply Nat.cast_le.mpr
    exact Finset.card_le_card_of_injOn (S.orderEmbOfFin rfl) hIdx
      (S.orderEmbOfFin rfl).injective.injOn
  have hAP : (S.filter (fun q=>N<q ∧ q≤2*N)).card=prattSeedDyadicAPCount N e.modulus := by
    unfold prattSeedDyadicAPCount
    congr 1
    ext q
    simp only [S,prattLiteralProgressionPrimeSet,prattSeedPrimeDyad,
      Finset.mem_filter,Finset.mem_Icc,Finset.mem_Ioc]
    exact ⟨fun ⟨⟨_,hP,hr⟩,hLo,hHi⟩=>⟨⟨⟨hLo,hHi⟩,hP⟩,hr⟩,
      fun ⟨⟨⟨hLo,hHi⟩,hP⟩,hr⟩=>⟨⟨⟨hP.one_lt.le,hHi.trans hX⟩,hP,hr⟩,hLo,hHi⟩⟩
  have HH := pratt_literal_progression_stripe_discrepancy X e.modulus N (2*N) e.stripes e.stripe
    (by omega) hJ hr
  change |(F.card:ℝ)-((S.filter (fun q=>N<q ∧ q≤2*N)).card:ℝ)/(e.stripes:ℝ)|≤1 at HH
  rw [hAP] at HH
  have hErr : prattSeedBVError N e.modulus ≤ prattSeedBVBudget N D :=
    Finset.single_le_sum (fun x _=>abs_nonneg ((prattSeedDyadicAPCount N x:ℝ)-
      ((prattSeedPrimeDyad N).card:ℝ)/(x.totient:ℝ))) (Finset.mem_Icc.mpr ⟨hd,hD⟩)
  have hCard : ((prattSeedPrimeDyad N).card:ℝ)/(e.modulus:ℝ)-prattSeedBVBudget N D≤
      (prattSeedDyadicAPCount N e.modulus:ℝ) := by
    have hdφ : (0:ℝ)<e.modulus.totient := by
      exact_mod_cast Nat.totient_pos.mpr (show 0<e.modulus by omega)
    have hW := div_le_div_of_nonneg_left (by positivity : 0≤((prattSeedPrimeDyad N).card:ℝ))
      hdφ (show (e.modulus.totient:ℝ)≤(e.modulus:ℝ) by exact_mod_cast Nat.totient_le e.modulus)
    have H := (abs_le.mp (show |(prattSeedDyadicAPCount N e.modulus:ℝ)-
         ((prattSeedPrimeDyad N).card:ℝ)/(e.modulus.totient:ℝ)|≤prattSeedBVBudget N D from hErr)).1
    linarith only [hW,H]
  have hS' := div_le_div_of_nonneg_right hCard (by positivity : 0≤(e.stripes:ℝ))
  rw [sub_div,div_div] at hS'
  change _≤(Q.card:ℝ)
  linarith only [(abs_le.mp HH).1,hFS,hS']

#print axioms pratt_seed_base_one_from_BV
end
end Pratt
