import Suite.PrattResumeIteratesSeedChoiceSuccess
import Suite.PrattResumeIteratesFactorBandPrime

namespace Pratt
open scoped BigOperators
open Classical
noncomputable section
set_option maxHeartbeats 5500000

/-- All exact-length spread paths, represented without repeated
labels at each top by their descending prime words. The restriction
q≤p^θ is literal at every link. At length zero the top is a seed. -/
def prattFixedSpreadWords (A : Finset ℕ) (θ : ℝ) : ℕ → ℕ → Finset (List ℕ)
  | 0,p => if p∈A ∧ p.Prime then {[]} else ∅
  | k+1,p => if p.Prime then
      ((p-1).primeFactors.filter (fun q : ℕ=>(q:ℝ)≤(p:ℝ)^θ)).biUnion
        (fun q=>(prattFixedSpreadWords A θ k q).image (List.cons q)) else ∅

theorem pratt_fixed_spread_words_length_chain (A : Finset ℕ) (θ : ℝ) (k : ℕ) :
    ∀ p w, w∈prattFixedSpreadWords A θ k p →
      w.length=k ∧ ∃ q∈A,PrimeChain q p k := by
  induction k with
  | zero =>
    intro p w hw
    rw [prattFixedSpreadWords] at hw
    split at hw
    · rename_i h
      have hw' : w=[] := Finset.mem_singleton.mp hw
      subst w
      exact ⟨rfl,p,h.1,PrimeChain.empty p⟩
    · simpa using hw
  | succ k ih =>
    intro p w hw
    rw [prattFixedSpreadWords] at hw
    split at hw
    · obtain ⟨r,hr,hw'⟩ := Finset.mem_biUnion.mp hw
      obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hw'
      obtain ⟨hvL,q,hq,hC⟩ := ih r v hv
      exact ⟨by simp [hvL],q,hq,pratt_seed_chain_append_top hC (Finset.mem_filter.mp hr).1⟩
    · simpa using hw

/-- A completely literal fixed-depth Bonferroni step. The analytic
main sum concerns actual distinct spread paths, and the subtracted
sum is the actual ordered pair collision count, divided by two. -/
theorem pratt_fixed_spread_exact_dyad_bonferroni (M k : ℕ) (A : Finset ℕ) (θ : ℝ) :
    (∑ p∈prattSeedPrimeDyad M,((prattFixedSpreadWords A θ k p).card:ℝ)) -
      (∑ p∈prattSeedPrimeDyad M,(((prattFixedSpreadWords A θ k p).offDiag.card):ℝ))/2 ≤
      (((prattSeedPrimeDyad M).filter (fun p=>∃ q∈A,PrimeChain q p k)).card:ℝ) := by
  let S := prattSeedPrimeDyad M
  let W (p : ℕ) := prattFixedSpreadWords A θ k p
  let G := S.filter (fun p=>∃ q∈A,PrimeChain q p k)
  have H (p : ℕ) (hp : p∈S) :
      ((W p).card:ℝ)-(((W p).offDiag.card):ℝ)/2 ≤ if p∈G then (1:ℝ) else 0 := by
    by_cases h : p∈G
    · rw [if_pos h]
      rw [Finset.offDiag_card,Nat.cast_sub (by
        have HH : (W p).card ≤ (W p).card * (W p).card :=
          by cases H : (W p).card with
             | zero => simp
             | succ n => exact Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
        exact HH),Nat.cast_mul]
      by_cases h₂ : (W p).card≤1
      · have H₂ : ((W p).card:ℝ)≤1 := by exact_mod_cast h₂
        have H₀ : (0:ℝ)≤((W p).card:ℝ) := by positivity
        nlinarith only [H₂,H₀,mul_nonneg H₀ (sub_nonneg.mpr H₂)]
      · have H₂ : (2:ℝ)≤((W p).card:ℝ) := by exact_mod_cast Nat.succ_le_of_lt (lt_of_not_ge h₂)
        have H₁ : (1:ℝ)≤((W p).card:ℝ) := by linarith
        nlinarith only [mul_nonneg (sub_nonneg.mpr H₂) (sub_nonneg.mpr H₁)]
    · rw [if_neg h]
      have hW : W p=∅ := Finset.eq_empty_iff_forall_not_mem.mpr (by
        intro w hw
        exact h (Finset.mem_filter.mpr ⟨hp,(pratt_fixed_spread_words_length_chain A θ k p w hw).2⟩))
      simp [hW]
  change (∑ p∈S,((W p).card:ℝ))-(∑ p∈S,(((W p).offDiag.card):ℝ))/2 ≤ (G.card:ℝ)
  rw [div_eq_mul_inv,Finset.sum_mul,←Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ p∈S,if p∈G then (1:ℝ) else 0 := by
      apply Finset.sum_le_sum
      intro p hp
      simpa only [div_eq_mul_inv] using H p hp
    _ = _ := by
      rw [←Finset.sum_filter]
      have hi : S.filter (fun p=>p∈G)=G :=
        Finset.filter_mem_eq_inter.trans (Finset.inter_eq_right.mpr (Finset.filter_subset _ _))
      rw [hi]
      simp

#print axioms pratt_fixed_spread_exact_dyad_bonferroni
/-- Exact recurrence for the actual paths: the image words for
different first factors are disjoint, and prepending preserves card. -/
theorem pratt_fixed_spread_word_count_succ (A : Finset ℕ) (θ : ℝ) (k p : ℕ)
    (hp : p.Prime) :
    (prattFixedSpreadWords A θ (k+1) p).card =
      ∑ q∈(p-1).primeFactors.filter (fun q : ℕ=>(q:ℝ)≤(p:ℝ)^θ),
        (prattFixedSpreadWords A θ k q).card := by
  rw [prattFixedSpreadWords,if_pos hp]
  rw [Finset.card_biUnion]
  · apply Finset.sum_congr rfl
    intro q _
    exact Finset.card_image_of_injective _ (fun _ _ e=>(List.cons.inj e).2)
  · intro a ha b hb hab
    apply Finset.disjoint_left.mpr
    intro w h₁ h₂
    obtain ⟨u,hu,hE⟩ := Finset.mem_image.mp h₁
    obtain ⟨v,hv,hF⟩ := Finset.mem_image.mp h₂
    exact hab (List.cons.inj (hE.trans hF.symm)).1

/-- The literal first moment after one exact extension. This
interchanges only finite sums and preserves the true spread condition;
analytic P can be applied to this exposed residue-1 progression row. -/
theorem pratt_fixed_spread_word_sum_succ (A : Finset ℕ) (θ : ℝ) (k M : ℕ) :
    (∑ p∈prattSeedPrimeDyad M,(prattFixedSpreadWords A θ (k+1) p).card) =
      ∑ q∈Finset.Icc 2 (2*M), (prattFixedSpreadWords A θ k q).card *
        (((prattSeedPrimeDyad M).filter (fun p : ℕ=>q∈(p-1).primeFactors ∧ (q:ℝ)≤(p:ℝ)^θ)).card) := by
  let S := prattSeedPrimeDyad M
  let U := Finset.Icc 2 (2*M)
  let f (q : ℕ) := (prattFixedSpreadWords A θ k q).card
  let H (p q : ℕ) := q∈(p-1).primeFactors ∧ (q:ℝ)≤(p:ℝ)^θ
  calc
    _ = ∑ p∈S,∑ q∈U,if H p q then f q else 0 := by
      apply Finset.sum_congr rfl
      intro p hp
      obtain ⟨hpI,hpP⟩ := Finset.mem_filter.mp hp
      rw [pratt_fixed_spread_word_count_succ A θ k p hpP,←Finset.sum_filter]
      have hEq : U.filter (H p)=(p-1).primeFactors.filter (fun q : ℕ=>(q:ℝ)≤(p:ℝ)^θ) := by
        ext q
        simp only [U,H,Finset.mem_filter,Finset.mem_Icc]
        constructor
        · exact fun ⟨_,hq⟩=>hq
        · intro ⟨hq,hw⟩
          obtain ⟨hqP,hqD,hp0⟩ := Nat.mem_primeFactors.mp hq
          have hL := (Nat.le_of_dvd (Nat.pos_of_ne_zero hp0) hqD).trans
            ((Nat.sub_le p 1).trans (Finset.mem_Ioc.mp hpI).2)
          exact ⟨⟨hqP.two_le,hL⟩,hq,hw⟩
      rw [hEq]
    _ = ∑ q∈U,∑ p∈S,if H p q then f q else 0 := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro q hq
      rw [←Finset.sum_filter]
      simp only [Finset.sum_const,nsmul_eq_mul,smul_eq_mul,mul_comm]
      rfl

#print axioms pratt_fixed_spread_word_sum_succ

/-- The source first-separation counting identity for real weight
cardinalities at a single actual top. The diagonal term leaves the
separation below the first link; the off-diagonal term is literal
ordered distinct children. -/
theorem pratt_fixed_spread_top_ordered_pairs_split (A : Finset ℕ) (θ : ℝ) (k p : ℕ) 
    (hp : p.Prime) :
    let B := (p-1).primeFactors.filter (fun q : ℕ=>(q:ℝ)≤(p:ℝ)^θ)
    let w : ℕ→ℝ := fun q=>((prattFixedSpreadWords A θ k q).card:ℝ)
    (((prattFixedSpreadWords A θ (k+1) p).offDiag.card):ℝ)=
      (∑ q∈B,(((prattFixedSpreadWords A θ k q).offDiag.card):ℝ))+
      ∑ q∈B,∑ r∈B,if q=r then (0:ℝ) else w q*w r := by
  dsimp only
  let B := (p-1).primeFactors.filter (fun q : ℕ=>(q:ℝ)≤(p:ℝ)^θ)
  let w : ℕ→ℝ := fun q=>((prattFixedSpreadWords A θ k q).card:ℝ)
  have hCard (S : Finset (List ℕ)) : (S.offDiag.card:ℝ) = (S.card:ℝ)*(S.card:ℝ)-(S.card:ℝ) := by
    have H : S.card≤S.card*S.card := by
      cases h : S.card with
      | zero => simp
      | succ n => exact Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    rw [Finset.offDiag_card,Nat.cast_sub H,Nat.cast_mul]
  have hR := congrArg (fun n : ℕ=>(n:ℝ)) (pratt_fixed_spread_word_count_succ A θ k p hp)
  simp only [Nat.cast_sum] at hR
  rw [hCard,hR]
  have hInter (q : ℕ) (hq : q∈B) :
      (∑ r∈B,if q=r then (0:ℝ) else w q*w r)=(∑ r∈B,w q*w r)-w q*w q := by
    have H : (∑ r∈B,if q=r then w q*w r else (0:ℝ))=w q*w q := by
      simp [eq_comm,hq]
    rw [←H,←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro r hr
    split <;> simp_all
  have hS : (∑ q∈B,∑ r∈B,if q=r then (0:ℝ) else w q*w r)=
      (∑ q∈B,w q)*(∑ q∈B,w q)-(∑ q∈B,w q*w q) := by
    rw [show (∑ q∈B,∑ r∈B,if q=r then (0:ℝ) else w q*w r)=
        ∑ q∈B,((∑ r∈B,w q*w r)-w q*w q) from Finset.sum_congr rfl hInter,
      Finset.sum_sub_distrib,Finset.sum_mul]
    congr 1
    apply Finset.sum_congr rfl
    intro q hq
    rw [Finset.mul_sum]
  change _=(∑ q∈B,(((prattFixedSpreadWords A θ k q).offDiag.card):ℝ))+
      ∑ q∈B,∑ r∈B,if q=r then (0:ℝ) else w q*w r
  simp_rw [hCard]
  change (∑ q∈B,w q)*(∑ q∈B,w q)-(∑ q∈B,w q)=
    (∑ q∈B,(w q*w q-w q))+∑ q∈B,∑ r∈B,if q=r then (0:ℝ) else w q*w r
  rw [hS,Finset.sum_sub_distrib]
  ring

/-- At a true first separation both prime children divide p−1, so
their product is the exact residue-1 modulus. The multiplier is
positive and unique, giving the source affine form without assumptions. -/
theorem pratt_fixed_spread_divergent_parent_modulus {p q r : ℕ} (hp : p.Prime)
    (hq : q∈(p-1).primeFactors) (hr : r∈(p-1).primeFactors) (hqr : q≠r) :
    ∃! a : ℕ, 0<a ∧ p=a*q*r+1 := by
  obtain ⟨hqP,hqD,_⟩ := Nat.mem_primeFactors.mp hq
  obtain ⟨hrP,hrD,_⟩ := Nat.mem_primeFactors.mp hr
  have hD : q*r∣p-1 := ((Nat.coprime_primes hqP hrP).mpr hqr).mul_dvd_of_dvd_of_dvd hqD hrD
  obtain ⟨a,ha⟩ := hD
  have hp2 := hp.two_le
  have ha0 : 0<a := by
    by_contra! h
    have haZ : a=0 := by omega
    rw [haZ,mul_zero] at ha
    omega
  refine ⟨a,⟨ha0,?_⟩,?_⟩
  · rw [show a*q*r=q*r*a by ring]
    omega
  · intro b hb
    have hE : (q*r)*b=(q*r)*a := by
      have H : b*q*r=q*r*b := by ring
      omega
    exact Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hqP.pos hrP.pos) hE

#print axioms pratt_fixed_spread_top_ordered_pairs_split
#print axioms pratt_fixed_spread_divergent_parent_modulus

end
end Pratt

