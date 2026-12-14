import Suite.PrattResumePressureReciprocalSecondMoment

namespace Pratt
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 1400000

def prattEulerEverDivisibleUpTo (M q : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Icc 1 M).filter (fun n=>∃ k, q∣phiAt n k)

/-- The exact integer lower transfer from a finite seed family with
distinct prime terminal labels. Every positive event is on the same
actual integer sample set. -/
theorem pratt_euler_seed_lower_integer (M q : ℕ) (hq : q.Prime)
    (P : Finset ℕ) (hP : P⊆prattTopLabelsFor M q) :
    let μ := ∑ p∈P,1/(p:ℝ)
    (max 0 ((M:ℝ)*μ-(P.card:ℝ)))^2 ≤
      ((prattEulerEverDivisibleUpTo M q).card:ℝ)*((M:ℝ)*(μ+μ^2)) := by
  classical
  let μ := ∑ p∈P,1/(p:ℝ)
  let S := P.biUnion (fun p=>(Finset.Icc 1 M).filter (fun n=>p∣n))
  have H (p : ℕ) (hp : p∈P) : p.Prime := (Finset.mem_filter.mp (hP hp)).2.1
  have B := pratt_reciprocal_moment_cover M P H
  have hS : S⊆prattEulerEverDivisibleUpTo M q := by
    intro n hn
    obtain ⟨p,hp,hn⟩:=Finset.mem_biUnion.mp hn
    obtain ⟨hI,hd⟩:=Finset.mem_filter.mp hn
    have hnP : 0<n := (Finset.mem_Icc.mp hI).1
    have hpath := (Finset.mem_filter.mp (hP hp)).2.2
    have hF := (pratt_euler_ever_prime_iff_ancestor hnP hq).mpr
      ⟨p,Nat.mem_primeFactors.mpr ⟨H p hp,hd,hnP.ne'⟩,hpath⟩
    exact Finset.mem_filter.mpr ⟨hI,hF⟩
  have HC : (S.card:ℝ)≤(prattEulerEverDivisibleUpTo M q).card := by exact_mod_cast Finset.card_le_card hS
  have hμ : 0≤μ := Finset.sum_nonneg (fun p _=>by positivity)
  exact B.trans (mul_le_mul_of_nonneg_right HC (by positivity))

/-- The prime model uses p ∣ n−1 rather than p ∣ n. This
is the exact deterministic transfer underneath the BV second moment;
it does not supply BV or the required reciprocal seed mass. -/
theorem pratt_euler_seed_prime_initial (n p q : ℕ) (hn : n.Prime) (hp : p.Prime)
    (hpath : Relation.ReflTransGen (cutoffHighChild 2) p q) (hd : p∣n-1) :
    ∃ k, q∣phiAt n (k+1) := by
  obtain ⟨w,hw,hEnd⟩:=cutoff_descendant_has_actual_word hp hp.two_le hpath
  have hp' : readPrimePath q w∣n.totient := by rwa [hEnd,Nat.totient_prime hn]
  have hE := pratt_word_dvd_euler_exact 2 n.totient q w hw hp'
  refine ⟨w.length,?_⟩
  unfold phiAt at hE ⊢
  rw [Function.iterate_succ_apply]
  exact hE

#print axioms pratt_euler_seed_lower_integer
#print axioms pratt_euler_seed_prime_initial
end
end Pratt
