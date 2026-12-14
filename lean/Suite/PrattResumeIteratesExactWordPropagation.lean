import Suite.PrattResumeCutoffWordExact
import Suite.PrattV14LateQueue
import Suite.PrattV14CarmichaelPersistence

namespace Pratt
set_option maxHeartbeats 1400000

theorem pratt_word_dvd_euler_exact (Y n q : ℕ) (w : List ℕ)
    (hw : cutoffPrimeWord Y q w) (hp : readPrimePath q w∣n) :
    q∣phiAt n w.length := by
  induction w generalizing q with
  | nil => exact hp
  | cons m w ih =>
    have hrp : (m*q+1).Prime := by
      simpa [readPrimePath] using (hw.2 1 (by simp)).2
    have hTail : cutoffPrimeWord Y (m*q+1) w :=
      ⟨fun a ha=>hw.1 a (List.mem_cons_of_mem _ ha),fun j hj=>hw.2 (j+1) (by simp; omega)⟩
    have hTailD : readPrimePath (m*q+1) w∣n := hp
    have hR := Nat.totient_dvd_of_dvd (ih (m*q+1) hTail hTailD)
    rw [Nat.totient_prime hrp] at hR
    rw [List.length_cons,phiAt_step]
    have H : q∣m*q+1-1 := by
      rw [Nat.add_sub_cancel,Nat.mul_comm]
      exact dvd_mul_right q m
    exact H.trans hR

theorem pratt_word_dvd_carmichael_exact (Y n q : ℕ) (w : List ℕ)
    (hn : 0<n) (hY : 3≤Y) (hw : cutoffPrimeWord Y q w)
    (hp : readPrimePath q w∣n) :
    q∣(groupCarmichael^[w.length]) n := by
  induction w generalizing q with
  | nil => exact hp
  | cons m w ih =>
    have H := hw.2 1 (by simp)
    change Y≤m*q+1 ∧ (m*q+1).Prime at H
    have hTail : cutoffPrimeWord Y (m*q+1) w :=
      ⟨fun a ha=>hw.1 a (List.mem_cons_of_mem _ ha),fun j hj=>hw.2 (j+1) (by simp; omega)⟩
    have hTailD : readPrimePath (m*q+1) w∣n := hp
    have hN : 0<(groupCarmichael^[w.length]) n := groupCarmichael_iterate_pos hn _
    have hrD := ih (m*q+1) hTail hTailD
    have hr := Nat.mem_primeFactors.mpr ⟨H.2,hrD,hN.ne'⟩
    have hC := groupCarmichael_odd_parent_dvd hN hr (by omega)
    rw [List.length_cons,Function.iterate_succ_apply']
    have hP : q∣m*q+1-1 := by
      rw [Nat.add_sub_cancel,Nat.mul_comm]
      exact dvd_mul_right q m
    exact hP.trans hC

/-- One literal large progression parent forces the entire supplied prime
power at the next time; it does not infer additive λ-valuations across
different parents. -/
theorem pratt_exact_one_step_power_install {p q a n : ℕ} (hn : 0<n) (hp : p.Prime)
    (hp2 : p≠2) (hd : p∣n) (hQ : q^a∣p-1) :
    q^a∣n.totient ∧ q^a∣groupCarmichael n := by
  have hT := Nat.totient_dvd_of_dvd hd
  rw [Nat.totient_prime hp] at hT
  have hC := groupCarmichael_odd_parent_dvd hn (Nat.mem_primeFactors.mpr ⟨hp,hd,hn.ne'⟩) hp2
  exact ⟨hQ.trans hT,hQ.trans hC⟩

#print axioms pratt_word_dvd_euler_exact
#print axioms pratt_word_dvd_carmichael_exact
#print axioms pratt_exact_one_step_power_install
end Pratt
