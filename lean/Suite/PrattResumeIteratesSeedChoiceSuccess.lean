import Suite.PrattResumeIteratesSeedAmplification
import Suite.PrattResumeIteratesOrderedProgressionStripe

namespace Pratt
open scoped BigOperators Finset
open Classical
noncomputable section
set_option maxHeartbeats 5000000

structure PrattIteratesSeedChoice where
  modulus : ℕ
  stripes : ℕ
  stripe : ℕ
  depth : ℕ
  deriving DecidableEq

def prattIteratesSeedChoiceBox (B K : ℕ) : Finset PrattIteratesSeedChoice :=
  let U := (Finset.range (B+1)).product
    (((Finset.range (B+1)).product (Finset.range (B+1))).product (Finset.range (K+1)))
  U.image (fun t=>⟨t.1,t.2.1.1,t.2.1.2,t.2.2⟩)

def prattIteratesSeedChoices (B K : ℕ) (H : ℕ → Prop) : Finset PrattIteratesSeedChoice :=
  (prattIteratesSeedChoiceBox B K).filter (fun e=>
    2≤e.modulus ∧ 0<e.stripes ∧ e.modulus*e.stripes≤B ∧ e.stripe<e.stripes ∧ 2≤e.depth ∧ H e.depth)

theorem pratt_iterates_seed_choices_mem (B K : ℕ) (H : ℕ → Prop) (e : PrattIteratesSeedChoice) :
    e∈prattIteratesSeedChoices B K H ↔
      2≤e.modulus ∧ 0<e.stripes ∧ e.modulus*e.stripes≤B ∧ e.stripe<e.stripes ∧ 2≤e.depth ∧ e.depth≤K ∧ H e.depth := by
  unfold prattIteratesSeedChoices prattIteratesSeedChoiceBox
  rw [Finset.mem_filter]
  constructor
  · rintro ⟨hBox,h⟩
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hBox
    have hk := Finset.mem_range.mp (Finset.mem_product.mp (Finset.mem_product.mp ht).2).2
    exact ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,Nat.le_of_lt_succ hk,h.2.2.2.2.2⟩
  · rintro ⟨hd,hJ,hB,hr,hk,hK,hH⟩
    have hdB := (Nat.le_mul_of_pos_right _ hJ).trans hB
    have hJB := (Nat.le_mul_of_pos_left _ (by omega : 0<e.modulus)).trans hB
    have hrB := hr.le.trans hJB
    apply And.intro _ ⟨hd,hJ,hB,hr,hk,hH⟩
    exact Finset.mem_image.mpr ⟨(e.modulus,((e.stripes,e.stripe),e.depth)),
      Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hdB),
        Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hJB),
          Finset.mem_range.mpr (Nat.lt_succ_of_le hrB)⟩,Finset.mem_range.mpr (Nat.lt_succ_of_le hK)⟩⟩,
      by cases e; rfl⟩

theorem pratt_iterates_seed_choices_card (B K : ℕ) (H : ℕ → Prop) :
    (prattIteratesSeedChoices B K H).card≤(B+1)^3*(K+1) := by
  apply (Finset.card_filter_le _ _).trans
  unfold prattIteratesSeedChoiceBox
  dsimp only
  apply Finset.card_image_le.trans
  change ((Finset.range (B+1)) ×ˢ (((Finset.range (B+1)) ×ˢ (Finset.range (B+1))) ×ˢ (Finset.range (K+1)))).card ≤ _
  simp only [Finset.card_product,Finset.card_range]
  ring_nf
  rfl

def PrattIteratesSeedAt (X : ℕ) (e : PrattIteratesSeedChoice) (j p : ℕ) : Prop :=
  let S := prattLiteralProgressionPrimeSet X e.modulus
  ∃ i : Fin S.card, i.val%e.stripes=e.stripe ∧
    PrimeChain (S.orderEmbOfFin rfl i) p (j-1)

def prattIteratesSeedSuccesses (X : ℕ) (P : Finset ℕ) (e : PrattIteratesSeedChoice)
    (j : ℕ) : Finset ℕ := P.filter (fun p=>PrattIteratesSeedAt X e j p)

theorem pratt_seed_chain_append_top {q p d r : ℕ} (h : PrimeChain q p d)
    (hr : p∈(r-1).primeFactors) : PrimeChain q r (d+1) := by
  induction h with
  | empty p => exact PrimeChain.descend hr (PrimeChain.empty r)
  | @descend q u p j hqu htail ih =>
    exact PrimeChain.descend hqu (ih hr)

/-- Prefix success at j-1 on a prime factor of p−1 yields actual
success at j for p. The prescribed stripe label remains unchanged. -/
theorem pratt_seed_success_prime_shift (X j q p : ℕ) (e : PrattIteratesSeedChoice)
    (hj : 2≤j) (hq : q.Prime) (hp : p.Prime) (hD : q∣p-1)
    (hS : PrattIteratesSeedAt X e (j-1) q) : PrattIteratesSeedAt X e j p := by
  obtain ⟨i,hi,hC⟩ := hS
  have hP : q∈(p-1).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hq,hD,by have := hp.two_le; omega⟩
  have H := pratt_seed_chain_append_top hC hP
  refine ⟨i,hi,?_⟩
  simpa only [show j-1-1+1=j-1 by omega] using H

def prattIteratesSeedFailure (S : Finset ℕ) (X B K : ℕ) (H : ℕ → Prop) : Finset ℕ :=
  S.filter (fun n=>∃ e∈prattIteratesSeedChoices B K H, ¬∃ p∈n.primeFactors,
    PrattIteratesSeedAt X e e.depth p)

/-- Original exact k- and k−1 depth amplification, with common
possible factors P, and analytic inputs only the reciprocal mass of
unsuccessful prefixes and the common low-factor exception. -/
theorem pratt_iterates_seed_failure_count
    (primeOnly : Bool) (M X B K k : ℕ) (P : Finset ℕ) (C : ℝ) (H : ℕ → Prop)
    (hM : 0<M) (hC : 0≤C) (hP : ∀ p∈P,p.Prime)
    (hRecip : ∀ e∈prattIteratesSeedChoices B K H,
      ∑ p∈P \ prattIteratesSeedSuccesses X P e (if primeOnly then e.depth-1 else e.depth),1/(p:ℝ)≤C) :
    let S := (Finset.Ioc M (2*M)).filter (fun n=>primeOnly=true→n.Prime)
    let f : ℕ→ℕ := if primeOnly then (fun n=>n-1) else id
    ((prattIteratesSeedFailure S X B K H).card:ℝ) ≤
      ((S.filter (fun n=>(P.filter (fun p=>p∣f n)).card<k)).card:ℝ)+
      (((B+1)^3*(K+1):ℕ):ℝ)*(((2*M:ℕ):ℝ)*C^k/(k.factorial:ℝ)) := by
  dsimp only
  let S := (Finset.Ioc M (2*M)).filter (fun n=>primeOnly=true→n.Prime)
  let f : ℕ→ℕ := if primeOnly then (fun n=>n-1) else id
  let I := prattIteratesSeedChoices B K H
  let G (e : PrattIteratesSeedChoice) :=
    prattIteratesSeedSuccesses X P e (if primeOnly then e.depth-1 else e.depth)
  have hF (n : ℕ) (hn : n∈S) : 1≤f n ∧ f n≤2*M := by
    have ⟨h₁,h₂⟩ := Finset.mem_Ioc.mp (Finset.mem_filter.mp hn).1
    cases primeOnly <;> simp [f] <;> omega
  have hInj : Set.InjOn f ↑S := by
    intro n hn a ha he
    have Hn := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hn).1).1
    have Ha := (Finset.mem_Ioc.mp (Finset.mem_filter.mp ha).1).1
    cases primeOnly <;> simp [f] at he <;> omega
  have hSub : prattIteratesSeedFailure S X B K H⊆prattSimultaneousFactorMiss S I f G := by
    intro n hn
    obtain ⟨hS,e,he,hFail⟩ := Finset.mem_filter.mp hn
    have hn0 : 0<n := (Nat.zero_le _).trans_lt (Finset.mem_Ioc.mp (Finset.mem_filter.mp hS).1).1
    refine Finset.mem_filter.mpr ⟨hS,e,he,?_⟩
    rintro ⟨p,hP',hdiv⟩
    obtain ⟨hpP,hSucc⟩ := Finset.mem_filter.mp hP'
    cases primeOnly with
    | false =>
      have hpD : p∣n := hdiv
      have hS' : PrattIteratesSeedAt X e e.depth p := hSucc
      exact hFail ⟨p,Nat.mem_primeFactors.mpr ⟨hP _ hpP,hpD,hn0.ne'⟩,hS'⟩
    | true =>
      have hnP : n.Prime := (Finset.mem_filter.mp hS).2 rfl
      have hpD : p∣n-1 := hdiv
      have hj := (pratt_iterates_seed_choices_mem B K H e).mp he |>.2.2.2.2.1
      have Htop := pratt_seed_success_prime_shift X e.depth p n e hj (hP p hpP) hnP hpD hSucc
      exact hFail ⟨n,Nat.mem_primeFactors.mpr ⟨hnP,dvd_rfl,hn0.ne'⟩,Htop⟩
  have HB := pratt_simultaneous_factor_miss_bound S P I f G (2*M) k C hC hP hF hInj
    (fun _ _=>Finset.filter_subset _ _) hRecip
  have Hcard : (I.card:ℝ)≤(((B+1)^3*(K+1):ℕ):ℝ) := by
    exact_mod_cast pratt_iterates_seed_choices_card B K H
  exact (show ((prattIteratesSeedFailure S X B K H).card:ℝ)≤_ by exact_mod_cast Finset.card_le_card hSub).trans
    (HB.trans (add_le_add_left (mul_le_mul_of_nonneg_right Hcard (by positivity)) _))

#print axioms pratt_iterates_seed_failure_count
end
end Pratt

