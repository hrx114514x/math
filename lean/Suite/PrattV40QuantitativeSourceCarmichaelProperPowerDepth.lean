import Suite.PrattResumeCarmichaelCleanDepth
import Suite.PrattV14QueuePotential

namespace QuantitativePratt

/-- Only the original proper prime powers are excluded; exponent-one
prime factors are handled by a genuine height branch. -/
def sourceNoLargeProperPower (W n : ℕ) : Prop :=
  ∀ q∈n.primeFactors, 2 ≤ n.factorization q → q^(n.factorization q)≤W

def sourcePrimeChild (p q : ℕ) : Prop := q∈Pratt.children p

theorem source_carmichael_prime_depth_clean (W : ℕ) :
    ∀ p,p.Prime →
    (∀ q,Relation.ReflTransGen sourcePrimeChild p q→sourceNoLargeProperPower W (q-1)) →
    Pratt.groupCarmichaelDepth p≤Pratt.height p+(1+Nat.log 2 W) := by
  intro p
  induction p using Nat.strong_induction_on with
  | h p ih =>
    intro hp hClean
    have hp1 := hp.one_lt
    have hpos : 0<p-1 := by omega
    rw [Pratt.groupCarmichaelDepth_step hp1,Pratt.groupCarmichael_prime hp]
    have H : Pratt.groupCarmichaelDepth (p-1) ≤ Pratt.height p+Nat.log 2 W := by
      rw [Pratt.groupCarmichaelDepth_prime_factorization hpos]
      apply Finset.sup_le
      intro q hq
      have hqP := Nat.prime_of_mem_primeFactors hq
      have hd := Nat.dvd_of_mem_primeFactors hq
      have hqp : q∈Pratt.children p := hq
      have hqE := hqP.factorization_pos_of_dvd hpos.ne' hd
      by_cases hE : (p-1).factorization q=1
      · rw [hE,pow_one]
        have hDown (r : ℕ) (hr : Relation.ReflTransGen sourcePrimeChild q r) :
            sourceNoLargeProperPower W (r-1) := hClean r (hr.head hqp)
        have H := ih q (Pratt.child_lt hqp) hqP hDown
        have H' := Pratt.child_height_strict hqp
        omega
      · have hW := hClean p Relation.ReflTransGen.refl q hq (by omega)
        have H := Pratt.groupCarmichael_depth_log (pow_pos hqP.pos ((p-1).factorization q))
        have H' := Nat.log_mono_right (b:=2) hW
        have hHeight := Pratt.child_height_strict hqp
        omega
    omega

theorem source_carmichael_integer_depth_clean (W J n : ℕ) (hn : 0<n)
    (hW : sourceNoLargeProperPower W n)
    (hHeight : ∀ p∈n.primeFactors,Pratt.height p≤J)
    (hDown : ∀ p∈n.primeFactors,∀ q,Relation.ReflTransGen sourcePrimeChild p q→
      sourceNoLargeProperPower W (q-1)) :
    Pratt.groupCarmichaelDepth n≤J+1+Nat.log 2 W := by
  rw [Pratt.groupCarmichaelDepth_prime_factorization hn]
  apply Finset.sup_le
  intro q hq
  have hp := Nat.prime_of_mem_primeFactors hq
  have hE := hp.factorization_pos_of_dvd hn.ne' (Nat.dvd_of_mem_primeFactors hq)
  by_cases h1 : n.factorization q=1
  · rw [h1,pow_one]
    have H := source_carmichael_prime_depth_clean W q hp (hDown q hq)
    have H' := hHeight q hq
    omega
  · have H := Pratt.groupCarmichael_depth_log (pow_pos hp.pos (n.factorization q))
    have H' := Nat.log_mono_right (b:=2) (hW q hq (by omega))
    omega

#print axioms source_carmichael_prime_depth_clean
#print axioms source_carmichael_integer_depth_clean
end QuantitativePratt
