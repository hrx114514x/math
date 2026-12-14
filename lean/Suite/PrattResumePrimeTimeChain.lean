import Suite.PrattResumePrimeTimeDefs
import Suite.PrattV14CarmichaelPersistence

namespace Pratt
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 4000000

/-- An actual predecessor chain can be followed with exactly one
link per iterate of Carmichael, not just with a bounded delay. -/
theorem pratt_primeChain_carmichael_time {n q p d : ℕ} (hn : 0<n)
    (hp : p∈n.primeFactors) (h : PrimeChain q p d) :
    q∈((groupCarmichael^[d]) n).primeFactors := by
  induction h with
  | empty p => exact hp
  | @descend q r p d hqr htail ih =>
    have hrM := ih hp
    have hr := Nat.prime_of_mem_primeFactors hrM
    have hr2 : r≠2 := by
      intro H
      subst r
      simp at hqr
    obtain ⟨hq,hd,_⟩ := Nat.mem_primeFactors.mp hqr
    have HH := groupCarmichael_odd_parent_dvd (groupCarmichael_iterate_pos hn d) hrM hr2
    rw [Function.iterate_succ_apply']
    exact Nat.mem_primeFactors.mpr ⟨hq,hd.trans HH,(groupCarmichael_pos (groupCarmichael_iterate_pos hn d)).ne'⟩

/-- In Euler time, the minimum appearance time equals the shortest
genuine Pratt-chain length from an initial prime. Stalls do not lower
the minimum. -/
theorem pratt_euler_first_shortest_chain (n q first last : ℕ) (hn : 0<n)
    (h : prattEulerFirstLast? n q=some (first,last)) :
    (∃ p∈n.primeFactors,PrimeChain q p first) ∧
      ∀ p∈n.primeFactors,∀ d,PrimeChain q p d→first≤d := by
  have H := (pratt_euler_first_last_spec n q first last hn).mp h
  have hLower (p : ℕ) (hp : p∈n.primeFactors) (d : ℕ) (hD : PrimeChain q p d) : first≤d := by
    have HL := pratt_primeChain_carmichael_time hn hp hD
    have hAct := pratt_carmichael_prime_times_subset n q hn
      ((pratt_carmichael_prime_times_mem n q d hn).mpr HL)
    exact (H.2.2 d ((pratt_euler_prime_times_mem n q d hn).mp hAct)).1
  obtain ⟨p,hp,d,hd,hD⟩ := ancestry_of_iterated_totient hn first q H.1
  have he : d=first := le_antisymm hd (hLower p hp d hD)
  exact ⟨⟨p,hp,he ▸ hD⟩,hLower⟩

/-- Exactly the same prime labels ever appear in Euler and Carmichael
dynamics, and their first occurrence times agree. Their last occurrence
times need not agree and no Carmichael late profile is asserted. -/
theorem pratt_carmichael_same_first (n q first last : ℕ) (hn : 0<n)
    (h : prattEulerFirstLast? n q=some (first,last)) :
    ∃ clast, prattCarmichaelFirstLast? n q=some (first,clast) ∧ clast≤last := by
  obtain ⟨p,hp,hD⟩ := (pratt_euler_first_shortest_chain n q first last hn h).1
  have HA := pratt_primeChain_carmichael_time hn hp hD
  have hL := (pratt_carmichael_prime_times_mem n q first hn).mpr HA
  let S := prattPrimeTimes groupCarmichael n q
  have hNE : S.Nonempty := ⟨first,hL⟩
  refine ⟨S.max' hNE, ?_,?_⟩
  · apply (pratt_first_last_some_iff groupCarmichael n q first _).mpr
    refine ⟨hL,Finset.max'_mem _ hNE,fun i hi=>⟨?_,Finset.le_max' _ _ hi⟩⟩
    have Phi := (pratt_first_last_some_iff Nat.totient n q first last).mp h
    exact (Phi.2.2 i (pratt_carmichael_prime_times_subset n q hn hi)).1
  · have Phi := (pratt_first_last_some_iff Nat.totient n q first last).mp h
    exact (Phi.2.2 _ (pratt_carmichael_prime_times_subset n q hn (Finset.max'_mem _ hNE))).2

#print axioms pratt_euler_first_shortest_chain
#print axioms pratt_carmichael_same_first
end
end Pratt
