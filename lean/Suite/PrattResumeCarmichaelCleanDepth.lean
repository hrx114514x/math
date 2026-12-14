import Suite.PrattV14CarmichaelPointwise
import Suite.PrattV14CarmichaelValuations
import Suite.PrattTruncation

namespace Pratt
set_option maxHeartbeats 1600000

/-- Absence of the two kinds of actual bad exact prime-power factors. -/
def cutoffPowerClean (Y n : ℕ) : Prop :=
  ∀ q∈n.primeFactors, (Y≤q → n.factorization q=1) ∧
    (q<Y → q^n.factorization q < Y^2)

/-- Downhill Pratt edges on the bases at or above the cutoff. -/
def cutoffHighChild (Y r q : ℕ) : Prop := Y≤q ∧ q∈children r

/-- The true group-exponent hitting time after removing high-chain prime-power
exceptions: a step to a low base costs at most the logarithm of its entire
last prime power, not the logarithm of the large starting prime. -/
theorem groupCarmichaelDepth_clean_prime (Y p : ℕ) (hY : 3≤Y)
    (hp : p.Prime) (hpY : Y≤p)
    (hc : ∀ q, Relation.ReflTransGen (cutoffHighChild Y) p q → cutoffPowerClean Y (q-1)) :
    groupCarmichaelDepth p ≤ cutoffHeight Y p+(2+Nat.log 2 (Y^2)) := by
  induction p using Nat.strong_induction_on with
  | h p ih =>
    have hp2 : 2<p := by omega
    have hpred : 0<p-1 := by omega
    rw [groupCarmichaelDepth_step (show 1<p by omega),groupCarmichael_prime hp]
    have H : groupCarmichaelDepth (p-1) ≤ cutoffHeight Y p+(1+Nat.log 2 (Y^2)) := by
      rw [groupCarmichaelDepth_prime_factorization hpred]
      apply Finset.sup_le
      intro q hq
      have hPrime := Nat.prime_of_mem_primeFactors hq
      obtain ⟨high,low⟩ := hc p Relation.ReflTransGen.refl q hq
      by_cases hqY : Y≤q
      · have hqp : q∈children p := hq
        have hR : ∀ r, Relation.ReflTransGen (cutoffHighChild Y) q r →
            cutoffPowerClean Y (r-1) :=
          fun r hr => hc r (hr.head ⟨hqY,hqp⟩)
        have hA := ih q (child_lt hqp) hPrime hqY hR
        have hB := cutoffHeight_le_of_child (Y:=Y) hp2 hqp hqY
        rw [high hqY,pow_one]
        omega
      · have hs := low (by omega)
        have hA := groupCarmichael_depth_log (pow_pos hPrime.pos ((p-1).factorization q))
        have hB := Nat.log_mono_right (b:=2) hs.le
        omega
    omega

theorem groupCarmichaelDepth_clean_integer (Y J n : ℕ) (hY : 3≤Y)
    (hn : 0<n) (hc : cutoffPowerClean Y n)
    (hHeight : ∀ p∈n.primeFactors,Y≤p → cutoffHeight Y p<J)
    (hDown : ∀ p∈n.primeFactors,Y≤p → ∀ q,
      Relation.ReflTransGen (cutoffHighChild Y) p q → cutoffPowerClean Y (q-1)) :
    groupCarmichaelDepth n ≤ J+1+Nat.log 2 (Y^2) := by
  rw [groupCarmichaelDepth_prime_factorization hn]
  apply Finset.sup_le
  intro q hq
  obtain ⟨high,low⟩ := hc q hq
  have hqP := Nat.prime_of_mem_primeFactors hq
  by_cases hqY : Y≤q
  · rw [high hqY,pow_one]
    have lo := hHeight q hq hqY
    have high := groupCarmichaelDepth_clean_prime Y q hY hqP hqY (hDown q hq hqY)
    omega
  · have hs := low (by omega)
    have hA := groupCarmichael_depth_log (pow_pos hqP.pos (n.factorization q))
    have hB := Nat.log_mono_right (b:=2) hs.le
    omega

#print axioms groupCarmichaelDepth_clean_prime
#print axioms groupCarmichaelDepth_clean_integer
end Pratt
