import Suite.PrattResumeIteratesExactWordPropagation
import Suite.PrattResumeCarmichaelReachWords

namespace Pratt
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 1950000

theorem pratt_euler_ancestor_exists {n q : ℕ} (hn : 0<n) (k : ℕ)
    (hq : q∈(phiAt n k).primeFactors) :
    ∃ p∈n.primeFactors,Relation.ReflTransGen (cutoffHighChild 2) p q := by
  induction k generalizing q with
  | zero =>
    exact ⟨q,hq,Relation.ReflTransGen.refl⟩
  | succ k ih =>
    rw [phiAt_step] at hq
    rcases parent_of_totient_prime (phiAt_pos hn k).ne' hq with hq|⟨r,hr,hqr⟩
    · exact ih hq
    · obtain ⟨p,hp,hpr⟩:=ih hr
      exact ⟨p,hp,hpr.tail ⟨(child_prime hqr).two_le,hqr⟩⟩

theorem pratt_euler_ever_prime_iff_ancestor {n q : ℕ} (hn : 0<n) (qP : q.Prime) :
    (∃ k, q∣phiAt n k) ↔
      ∃ p∈n.primeFactors,Relation.ReflTransGen (cutoffHighChild 2) p q := by
  constructor
  · rintro ⟨k,hk⟩
    exact pratt_euler_ancestor_exists hn k (Nat.mem_primeFactors.mpr ⟨qP,hk,(phiAt_pos hn k).ne'⟩)
  · rintro ⟨p,hp,hpath⟩
    have hpP := Nat.prime_of_mem_primeFactors hp
    obtain ⟨w,hw,hEnd⟩ := cutoff_descendant_has_actual_word hpP hpP.two_le hpath
    refine ⟨w.length,pratt_word_dvd_euler_exact 2 n q w hw ?_⟩
    rw [hEnd]
    exact Nat.dvd_of_mem_primeFactors hp

def prattTopLabelsFor (N q : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Icc 2 N).filter (fun p=>p.Prime ∧ Relation.ReflTransGen (cutoffHighChild 2) p q)

def prattEulerEverDivisibleDyad (M q : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Icc (M+1) (2*M)).filter (fun n=>∃ k, q∣phiAt n k)

/-- Literal local upper criterion for the integer model: each prime top
label contributes its actual reciprocal mass. No assertion about the
corresponding shifted-prime distribution or a growing tuple is assumed. -/
theorem pratt_euler_ever_dyad_count (M q : ℕ) (qP : q.Prime) :
    ((prattEulerEverDivisibleDyad M q).card:ℝ)≤
      (2*(M:ℝ))*(∑ p∈prattTopLabelsFor (2*M) q,1/(p:ℝ)) := by
  classical
  let S := prattTopLabelsFor (2*M) q
  let D (p : ℕ) := (Finset.Icc 1 (2*M)).filter (fun n=>p∣n)
  have hSub : prattEulerEverDivisibleDyad M q⊆S.biUnion D := by
    intro n hn
    obtain ⟨hI,hE⟩:=Finset.mem_filter.mp hn
    obtain ⟨hMn,hnM⟩:=Finset.mem_Icc.mp hI
    have hnP : 0<n := by omega
    obtain ⟨p,hp,hpath⟩:=(pratt_euler_ever_prime_iff_ancestor hnP qP).mp hE
    have hd := Nat.dvd_of_mem_primeFactors hp
    have hpP := Nat.prime_of_mem_primeFactors hp
    have hpM := (Nat.le_of_dvd hnP hd).trans hnM
    refine Finset.mem_biUnion.mpr ⟨p,?_,Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hnP,hnM⟩,hd⟩⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpP.two_le,hpM⟩,hpP,hpath⟩
  calc
    _ ≤ ∑ p∈S,((D p).card:ℝ) := by
      exact_mod_cast (Finset.card_le_card hSub).trans Finset.card_biUnion_le
    _ ≤ ∑ p∈S,(2*(M:ℝ))*(1/(p:ℝ)) := by
      apply Finset.sum_le_sum
      intro p hp
      have hp0 := (Finset.mem_filter.mp hp).2.1.pos
      have H := pratt_card_positive_multiples_le (2*M) p hp0
      push_cast at H
      exact H.trans_eq (by ring)
    _ = _ := by rw [Finset.mul_sum]

#print axioms pratt_euler_ever_prime_iff_ancestor
#print axioms pratt_euler_ever_dyad_count
end
end Pratt
