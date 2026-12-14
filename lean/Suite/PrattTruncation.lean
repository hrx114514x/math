import Suite.Pratt
import Suite.PrattIterates

/-! Exact cutoff reduction in the final paragraph of
`supplements/pratt/pratt.tex`, §6. This takes the truncated height estimate
as input, and checks the step from truncated to unrestricted height on actual
Pratt trees. -/

namespace Pratt

def cutoffHeight (Y p : ℕ) : ℕ :=
  if p ≤ 2 ∨ p < Y then 0 else
    ((children p).filter (fun q => Y ≤ q)).attach.sup
      (fun q => cutoffHeight Y q.1 + 1)
termination_by p
decreasing_by exact child_lt (Finset.mem_filter.mp q.2).1

theorem cutoffHeight_small {Y p : ℕ} (hp : p < Y) : cutoffHeight Y p = 0 := by
  rw [cutoffHeight, if_pos (Or.inr hp)]

theorem cutoffHeight_le_of_child {Y p q : ℕ} (hp : 2 < p)
    (hq : q ∈ children p) (hY : Y ≤ q) :
    cutoffHeight Y q + 1 ≤ cutoffHeight Y p := by
  have hpY : Y ≤ p := hY.trans (child_lt hq).le
  conv_rhs => rw [cutoffHeight, if_neg (by omega)]
  exact Finset.le_sup (f := fun x => cutoffHeight Y x.1 + 1)
    (Finset.mem_attach _ (⟨q, Finset.mem_filter.mpr ⟨hq,hY⟩⟩ :
      ((children p).filter (fun r => Y ≤ r))))

/-- At most one link crosses the cutoff; the heights of subtrees below it are
    bounded by the logarithm of the cutoff, independently of the upper path. -/
theorem height_le_cutoffHeight_add_log (Y p : ℕ) (hp : p.Prime) :
    height p ≤ cutoffHeight Y p + (1 + Nat.log 2 Y) := by
  induction p using Nat.strong_induction_on with
  | h p ih =>
    by_cases hp2 : p ≤ 2
    · have heq : p = 2 := by have := hp.two_le; omega
      subst p
      simp [height_two]
    · rw [height_step (by omega), Finset.sup_le_iff]
      intro q hq
      by_cases hqY : Y ≤ q
      · have hc := cutoffHeight_le_of_child (Y := Y) (by omega) hq hqY
        have hh := ih q (child_lt hq) (child_prime hq)
        omega
      · have h := height_le_log q (child_prime hq)
        have hl : Nat.log 2 q ≤ Nat.log 2 Y := Nat.log_mono_right (by omega)
        omega

/-- In a prime interval bounded above by Q², labels exceeding Q have at
    most one parent dividing a given successor minus one. This justifies
    nonmerging of the concrete rooted path trees in §4 and §5. -/
theorem child_unique_above_sqrt {Q p q r : ℕ} (hp : p ≤ Q * Q)
    (hq : q ∈ children p) (hr : r ∈ children p)
    (hQq : Q < q) (hQr : Q < r) : q = r := by
  by_contra hne
  have hc : q.Coprime r :=
    (Nat.coprime_primes (child_prime hq) (child_prime hr)).mpr hne
  have hd := hc.mul_dvd_of_dvd_of_dvd
    (Nat.dvd_of_mem_primeFactors hq) (Nat.dvd_of_mem_primeFactors hr)
  have hprod : q * r ≤ p - 1 := Nat.le_of_dvd (by have := child_lt hq; omega) hd
  have h1 : Q * Q ≤ Q * r := Nat.mul_le_mul_left Q hQr.le
  have h2 : Q * r < q * r := Nat.mul_lt_mul_of_pos_right hQq (by omega)
  omega

#print axioms height_le_cutoffHeight_add_log
#print axioms child_unique_above_sqrt
end Pratt
