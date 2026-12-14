import Suite.PrattResumeEarlyMass
import Suite.PrattV14CarmichaelDepth

namespace Pratt
noncomputable section
set_option maxHeartbeats 3400000

def prattEarlyBelow : ℕ→ℕ→Finset ℕ
  | 0,p => {p}
  | k+1,p => insert p ((p-1).primeFactors.biUnion (prattEarlyBelow k))

theorem pratt_early_below_extend (k p r q : ℕ) (hr : r∈prattEarlyBelow k p)
    (hqr : q∈(r-1).primeFactors) : q∈prattEarlyBelow (k+1) p := by
  induction k generalizing p with
  | zero =>
    have h : r=p := Finset.mem_singleton.mp hr
    subst r
    exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨q,hqr,Finset.mem_singleton_self _⟩)
  | succ k ih =>
    rw [prattEarlyBelow] at hr ⊢
    rcases Finset.mem_insert.mp hr with rfl|H
    · exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨q,hqr,by
        simp [prattEarlyBelow]⟩)
    · obtain ⟨c,hc,hrc⟩ := Finset.mem_biUnion.mp H
      exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨c,hc,ih c hrc⟩)

theorem pratt_chain_mem_early_below {q p d : ℕ} (h : PrimeChain q p d) :
    ∀ k, d≤k → q∈prattEarlyBelow k p := by
  induction h with
  | empty p =>
    intro k _
    cases k <;> simp [prattEarlyBelow]
  | @descend q r p d hqr hrp ih =>
    intro k hk
    cases k with
    | zero => omega
    | succ k => exact pratt_early_below_extend k p r q (ih k (by omega)) hqr

theorem pratt_early_below_card_weight (z : ℝ) (hz : 0≤z) (hz1 : z≤1) (k p : ℕ) :
    z^k*(prattEarlyBelow k p).card≤prattEarlyMass z k p := by
  induction k generalizing p with
  | zero => simp [prattEarlyBelow,prattEarlyMass]
  | succ k ih =>
    let S := (p-1).primeFactors
    let U := S.biUnion (prattEarlyBelow k)
    have HC : (prattEarlyBelow (k+1) p).card≤1+∑ q∈S,(prattEarlyBelow k q).card := by
      change (insert p U).card≤_
      have H := Finset.card_biUnion_le (s:=S) (t:=prattEarlyBelow k)
      change U.card≤_ at H
      have J := Finset.card_insert_le p U
      omega
    have HZ : 0≤z^(k+1) := pow_nonneg hz _
    have H1 : z^(k+1)≤1 := pow_le_one₀ hz hz1
    calc
      _ ≤ z^(k+1)*((1+∑ q∈S,(prattEarlyBelow k q).card:ℕ):ℝ) :=
        mul_le_mul_of_nonneg_left (by exact_mod_cast HC) HZ
      _ = z^(k+1)+z*∑ q∈S,z^k*(prattEarlyBelow k q).card := by
        push_cast
        rw [mul_add,mul_one,pow_succ,← Finset.mul_sum]
        ring
      _ ≤ 1+z*∑ q∈S,prattEarlyMass z k q :=
        add_le_add H1 (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun q _=>ih q) hz)
      _ = _ := rfl

theorem pratt_early_mass_fuel_mono (z : ℝ) (hz : 0≤z) (p : ℕ) :
    Monotone (fun k=>prattEarlyMass z k p) := by
  have H (k p : ℕ) : prattEarlyMass z k p≤prattEarlyMass z (k+1) p := by
    induction k generalizing p with
    | zero =>
      exact le_add_of_nonneg_right (mul_nonneg hz (Finset.sum_nonneg fun q _=>by norm_num [prattEarlyMass]))
    | succ k ih =>
      simp only [prattEarlyMass]
      exact add_le_add_left (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun q _=>ih q) hz) _
  exact monotone_nat_of_le_succ (fun k=>H k p)

theorem pratt_mass_le_full (z : ℝ) (hz : 0≤z) (k p : ℕ) (hp : p.Prime) :
    prattEarlyMass z k p≤prattFullEarlyMass z p := by
  by_cases H : k≤p
  · exact pratt_early_mass_fuel_mono z hz p H
  · exact (pratt_early_mass_stable z p k p hp (by omega) le_rfl).le

theorem pratt_groupCarmichael_dvd_totient {n : ℕ} (hn : 0<n) : groupCarmichael n∣n.totient := by
  letI : NeZero n := ⟨hn.ne'⟩
  have h := Group.exponent_dvd_card (G := (ZMod n)ˣ)
  rwa [ZMod.card_units_eq_totient] at h

theorem pratt_groupCarmichael_iterate_dvd_totient {n : ℕ} (hn : 0<n) (k : ℕ) :
    (groupCarmichael^[k]) n∣(Nat.totient^[k]) n := by
  induction k with
  | zero => exact dvd_rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    exact (pratt_groupCarmichael_dvd_totient (groupCarmichael_iterate_pos hn k)).trans (Nat.totient_dvd_of_dvd ih)

theorem pratt_early_weighted_card_of_ancestry (z : ℝ) (hz : 0<z) (hz1 : z≤1)
    (k n : ℕ) (S : Finset ℕ) (hS : ∀ q∈S,∃ p∈n.primeFactors,∃ d≤k,PrimeChain q p d) :
    (S.card:ℝ)≤z^(- (k:ℤ))*∑ p∈n.primeFactors,prattFullEarlyMass z p := by
  have hsub : S⊆n.primeFactors.biUnion (prattEarlyBelow k) := by
    intro q hq
    obtain ⟨p,hp,d,hd,hr⟩ := hS q hq
    exact Finset.mem_biUnion.mpr ⟨p,hp,pratt_chain_mem_early_below hr k hd⟩
  have HC := (Finset.card_le_card hsub).trans (Finset.card_biUnion_le (s:=n.primeFactors) (t:=prattEarlyBelow k))
  have H : z^k*(S.card:ℝ) ≤ ∑ p∈n.primeFactors,prattFullEarlyMass z p := by
    calc
      _ ≤ z^k*((∑ p∈n.primeFactors,(prattEarlyBelow k p).card:ℕ):ℝ) :=
        mul_le_mul_of_nonneg_left (by exact_mod_cast HC) (pow_nonneg hz.le _)
      _ = ∑ p∈n.primeFactors,z^k*(prattEarlyBelow k p).card := by push_cast; rw [Finset.mul_sum]
      _ ≤ _ := Finset.sum_le_sum fun p hp=>
        (pratt_early_below_card_weight z hz.le hz1 k p).trans
          (pratt_mass_le_full z hz.le k p (Nat.prime_of_mem_primeFactors hp))
  rw [zpow_neg,zpow_natCast,inv_mul_eq_div]
  exact (le_div_iff₀ (pow_pos hz _)).mpr (by simpa only [mul_comm] using H)

theorem pratt_early_iterate_omega_bound (z : ℝ) (hz : 0<z) (hz1 : z≤1)
    (k n : ℕ) (hn : 0<n) :
    ((((Nat.totient^[k]) n).primeFactors.card:ℕ):ℝ)≤z^(-(k:ℤ))*∑ p∈n.primeFactors,prattFullEarlyMass z p ∧
    ((((groupCarmichael^[k]) n).primeFactors.card:ℕ):ℝ)≤z^(-(k:ℤ))*∑ p∈n.primeFactors,prattFullEarlyMass z p := by
  have hy : 0<(Nat.totient^[k]) n := by
    induction k with
    | zero => exact hn
    | succ k ih => rw [Function.iterate_succ_apply']; exact Nat.totient_pos.mpr ih
  refine ⟨pratt_early_weighted_card_of_ancestry z hz hz1 k n _ (fun q hq=>ancestry_of_iterated_totient hn k q hq),
    pratt_early_weighted_card_of_ancestry z hz hz1 k n _ ?_⟩
  intro q hq
  obtain ⟨hP,hD,_⟩ := Nat.mem_primeFactors.mp hq
  exact ancestry_of_iterated_totient hn k q
    (Nat.mem_primeFactors.mpr ⟨hP,hD.trans (pratt_groupCarmichael_iterate_dvd_totient hn k),hy.ne'⟩)

#print axioms pratt_early_iterate_omega_bound
end
end Pratt
