import Suite.PrattV14CarmichaelFormula

namespace Pratt
noncomputable section
set_option maxHeartbeats 650000

theorem foldl_nat_lcm_dvd_iff (f : ℕ → ℕ) (l : List ℕ) (seed z : ℕ) :
    l.foldl (fun a p => Nat.lcm a (f p)) seed ∣ z ↔ seed ∣ z ∧ ∀ p ∈ l, f p ∣ z := by
  induction l generalizing seed with
  | nil => simp
  | cons p t ih =>
    simp only [List.foldl_cons,ih,Nat.lcm_dvd_iff,List.mem_cons]
    constructor
    · rintro ⟨⟨hS,hp⟩,ht⟩
      exact ⟨hS,fun z hz => hz.elim (fun H=>H.symm ▸ hp) (ht z)⟩
    · rintro ⟨hs,h⟩
      exact ⟨⟨hs,h p (Or.inl rfl)⟩,fun q hq => h q (Or.inr hq)⟩

theorem mem_eraseDups_loop_actual {α : Type*} [BEq α] [LawfulBEq α]
    (x : α) (l acc : List α) :
    x ∈ List.eraseDups.loop l acc ↔ x∈l ∨ x∈acc := by
  induction l generalizing acc with
  | nil => simp [List.eraseDups.loop]
  | cons a tl ih =>
    rw [List.eraseDups.loop,List.elem_eq_mem]
    by_cases HA : a∈acc
    · simp only [HA,decide_true,ih,List.mem_cons]
      constructor
      · intro H; tauto
      · rintro ((rfl|H)|H)
        · exact Or.inr HA
        · exact Or.inl H
        · exact Or.inr H
    · simp only [HA,decide_false,ih,List.mem_cons]
      tauto

theorem mem_eraseDups_actual {α : Type*} [BEq α] [LawfulBEq α] (x : α) (l : List α) :
    x ∈ l.eraseDups ↔ x∈l := by
  simp only [List.eraseDups,mem_eraseDups_loop_actual,List.not_mem_nil,or_false]

theorem carFormula_dvd_iff (n z : ℕ) :
    carFormula n ∣ z ↔ ∀ p ∈ n.primeFactors, carBlock p (n.factorization p) ∣ z := by
  have H := foldl_nat_lcm_dvd_iff
    (fun p => carBlock p (n.primeFactorsList.count p)) n.primeFactorsList.eraseDups 1 z
  simpa only [carFormula,Nat.primeFactorsList_count_eq,Nat.primeFactors,one_dvd,true_and,
    List.mem_toFinset,mem_eraseDups_actual] using H

/-- The previously audited finite arithmetic program is now proved
    exactly equal to the true unit-group exponent at every positive modulus. -/
theorem carFormula_eq_unit_group {n : ℕ} (hn : 0<n) :
    carFormula n = groupCarmichael n := by
  rw [groupCarmichael_prime_factorization hn]
  apply Nat.dvd_antisymm
  · exact (carFormula_dvd_iff n _).mpr (fun p hp => Finset.dvd_lcm hp)
  · exact Finset.lcm_dvd ((carFormula_dvd_iff n _).mp dvd_rfl)

@[simp] theorem groupCarmichaelDepth_one : groupCarmichaelDepth 1=0 := by
  exact Nat.le_zero.mp ((groupCarmichaelDepth_le_iff (by decide : 0<1) 0).mpr rfl)

theorem groupCarmichaelDepth_step {n : ℕ} (hn : 1<n) :
    groupCarmichaelDepth n = 1+groupCarmichaelDepth (groupCarmichael n) := by
  have hp : 0<n := by omega
  have hNext := groupCarmichael_pos hp
  have H : groupCarmichaelDepth n ≤ groupCarmichaelDepth (groupCarmichael n)+1 := by
    apply (groupCarmichaelDepth_le_iff hp _).mpr
    rw [Function.iterate_succ_apply]
    exact groupCarmichaelDepth_spec hNext
  have hD : groupCarmichaelDepth n ≠ 0 := by
    intro H
    have H' := groupCarmichaelDepth_spec hp
    rw [H] at H'
    change n=1 at H'
    omega
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero hD
  have H₀ := groupCarmichaelDepth_spec hp
  rw [hk,Function.iterate_succ_apply] at H₀
  have H₁ := (groupCarmichaelDepth_le_iff hNext _).mpr H₀
  omega

theorem carDepthFuel_exact (k n : ℕ) (hn : 0<n) :
    carDepthFuel k n = min k (groupCarmichaelDepth n) := by
  induction k generalizing n with
  | zero => simp [carDepthFuel]
  | succ k ih =>
    by_cases H : n≤1
    · have Hn : n=1 := by omega
      subst n
      simp [carDepthFuel]
    · have hlt : 1<n := by omega
      rw [carDepthFuel,if_neg H,carFormula_eq_unit_group hn,
        ih _ (groupCarmichael_pos hn),groupCarmichaelDepth_step hlt]
      omega

theorem groupCarmichaelDepth_le_pred {n : ℕ} (hn : 0<n) :
    groupCarmichaelDepth n ≤ n-1 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
      by_cases H : n≤1
      · have Hn : n=1 := by omega
        subst n
        simp
      · have hlt : 1<n := by omega
        have hPos := groupCarmichael_pos hn
        have hDec := groupCarmichael_decreases hlt
        have H' := ih _ hDec hPos
        rw [groupCarmichaelDepth_step hlt]
        omega

/-- The finite-audit program's stopping-time function is exact on
    every positive input (its fuel of n cannot truncate the real orbit). -/
theorem carDepth_eq_true_depth {n : ℕ} (hn : 0<n) :
    carDepth n = groupCarmichaelDepth n := by
  rw [carDepth,carDepthFuel_exact _ _ hn,min_eq_right]
  exact (groupCarmichaelDepth_le_pred hn).trans (Nat.sub_le _ _)

#print axioms carFormula_eq_unit_group
#print axioms carDepth_eq_true_depth
end
end Pratt
