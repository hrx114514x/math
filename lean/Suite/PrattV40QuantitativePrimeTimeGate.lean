import Suite.PrattV40QuantitativeMoments
import Suite.PrattV40QuantitativeLocalAssemble

namespace QuantitativePratt
open scoped BigOperators
noncomputable section
open Classical

/-- Exact first/second moment bookkeeping for the source's tests indexed
by prime and observed time, including the same-prime different-time terms. -/
theorem prime_time_observation_moments {Ω P J : Type*} (W : Finset Ω)
    (S : Finset P) (T : Finset J) (ρ : Ω → ℝ) (z : Ω → P × J → ℝ)
    (l c0 c1 c2 : ℝ) (hc0 : 0 ≤ c0) (hc1 : 0 ≤ c1) (hc2 : 0 ≤ c2)
    (hl : ∀ i ∈ S.product T, l ≤ ∑ x ∈ W, ρ x*z x i)
    (hDiag : ∀ i ∈ S.product T, (∑ x ∈ W, ρ x*z x i*z x i) ≤ c0)
    (hSame : ∀ i ∈ S.product T, ∀ j ∈ S.product T, i ≠ j → i.1 = j.1 →
      (∑ x ∈ W, ρ x*z x i*z x j) ≤ c1)
    (hDiff : ∀ i ∈ S.product T, ∀ j ∈ S.product T, i.1 ≠ j.1 →
      (∑ x ∈ W, ρ x*z x i*z x j) ≤ c2) :
    (S.card : ℝ)*T.card*l ≤ (∑ x ∈ W, ρ x * ∑ i ∈ S.product T, z x i) ∧
      (∑ x ∈ W, ρ x * (∑ i ∈ S.product T, z x i)^2) ≤
        (S.card:ℝ)*T.card*(c0+(T.card:ℝ)*c1+((S.card:ℝ)*T.card)*c2) := by
  classical
  let I := S.product T
  obtain ⟨h1,h2⟩ := residue_hit_moments W I ρ z
  constructor
  · rw [h1]
    calc
      _ = ∑ _i ∈ I, l := by simp [I]
      _ ≤ _ := Finset.sum_le_sum hl
  · rw [h2]
    have hloc (i : P × J) (hi : i ∈ I) (j : P × J) (hj : j ∈ I) :
        (∑ x ∈ W, ρ x*z x i*z x j) ≤
          (if i = j then c0 else 0) + (if i.1 = j.1 then c1 else 0) + c2 := by
      by_cases he : i = j
      · subst j
        simp only [if_true]
        linarith [hDiag i hi]
      · simp only [if_neg he, zero_add]
        by_cases hs : i.1 = j.1
        · rw [if_pos hs]
          linarith [hSame i hi j hj he hs]
        · rw [if_neg hs,zero_add]
          exact hDiff i hi j hj hs
    have hRow (i : P × J) (hi : i ∈ I) :
        (∑ j ∈ I, ((if i = j then c0 else 0) + (if i.1 = j.1 then c1 else 0) + c2)) =
          c0+(T.card:ℝ)*c1+((S.card:ℝ)*T.card)*c2 := by
      simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', hi, ite_true]
      have hx : (∑ j ∈ I, if i.1 = j.1 then c1 else 0) = (T.card:ℝ)*c1 := by
        have hs := (Finset.mem_product.mp hi).1
        unfold I
        have H : (∑ j ∈ S.product T, if i.1 = j.1 then c1 else 0) =
            ∑ p ∈ S, ∑ _t ∈ T, if i.1 = p then c1 else 0 :=
          Finset.sum_product S T (fun j : P × J => if i.1 = j.1 then c1 else 0)
        rw [H]
        simp only [Finset.sum_const, nsmul_eq_mul, mul_ite, mul_zero]
        have hz : (∑ x ∈ S.erase i.1, if i.1 = x then (T.card:ℝ)*c1 else 0) = 0 :=
          Finset.sum_eq_zero (fun x hx => if_neg (Finset.mem_erase.mp hx).1.symm)
        have hh := Finset.sum_erase_add S (fun x => if i.1 = x then (T.card:ℝ)*c1 else 0) hs
        simpa [hz] using hh.symm
      rw [hx]
      simp [I, (Finset.mem_product.mp hi).1, (Finset.mem_product.mp hi).2]
    calc
      _ ≤ ∑ i ∈ I, ∑ j ∈ I, ((if i = j then c0 else 0) + (if i.1 = j.1 then c1 else 0) + c2) :=
        Finset.sum_le_sum (fun i hi => Finset.sum_le_sum (fun j hj => hloc i hi j hj))
      _ = ∑ _i ∈ I, (c0+(T.card:ℝ)*c1+((S.card:ℝ)*T.card)*c2) :=
        Finset.sum_congr rfl hRow
      _ = _ := by simp [I] <;> ring

/-- A concrete finite version of the uniform loss at a good pivot.
The source's residue estimates imply these three kinds of test bounds;
the cardinal inputs are the ordinary single-interval density window. -/
theorem prime_time_light_continuation_gate {Ω P J : Type*} (W G A : Finset Ω)
    (S : Finset P) (T : Finset J) (ρ : Ω → ℝ) (z : Ω → P × J → ℝ)
    (n c1 : ℝ) (hn : 0 < n) (hc1 : 0 ≤ c1)
    (hρ : ∀ x ∈ W, 0 ≤ ρ x) (hZ : ∀ x ∈ W, ∀ i ∈ S.product T, 0 ≤ z x i)
    (hTot : (∑ x ∈ W, ρ x) = 1) (hAG : A ⊆ G) (hGW : G ⊆ W)
    (hAvoid : ∀ x ∈ A, ∀ i ∈ S.product T, z x i = 0)
    (hlo : n/8 ≤ (S.card:ℝ) * T.card) (hhi : (S.card:ℝ)*T.card ≤ 2*n)
    (hSameTotal : (S.card:ℝ)*(T.card:ℝ)^2*c1 ≤ 1)
    (hTests : 1/2 ≤ ∑ x ∈ G, ρ x →
      (∀ i ∈ S.product T, 1/(8*n) ≤ ∑ x ∈ W, ρ x*z x i) ∧
      (∀ i ∈ S.product T, (∑ x ∈ W, ρ x*z x i*z x i) ≤ 5/(4*n)) ∧
      (∀ i ∈ S.product T, ∀ j ∈ S.product T, i ≠ j → i.1 = j.1 →
        (∑ x ∈ W, ρ x*z x i*z x j) ≤ c1) ∧
      (∀ i ∈ S.product T, ∀ j ∈ S.product T, i.1 ≠ j.1 →
        (∑ x ∈ W, ρ x*z x i*z x j) ≤ 3/n^2)) :
    (∑ x ∈ A, ρ x) ≤ 1-1/65536 := by
  let Z := fun x => ∑ i ∈ S.product T, z x i
  have hp (x : Ω) (hx : x ∈ W) : 0 ≤ Z x := Finset.sum_nonneg (fun i hi => hZ x hx i hi)
  have ha (x : Ω) (hx : x ∈ A) : Z x = 0 := Finset.sum_eq_zero (hAvoid x hx)
  have H := coupled_continuation_light_bound W G A ρ Z (1/64) 16 (by norm_num) (by norm_num)
    hρ hp hTot hAG hGW ha (by
      intro h
      obtain ⟨ht1,ht2,ht3,ht4⟩ := hTests h
      have C := prime_time_observation_moments W S T ρ z (1/(8*n)) (5/(4*n)) c1 (3/n^2)
        (by positivity) hc1 (by positivity) ht1 ht2 ht3 ht4
      let D := (S.card:ℝ)*T.card
      have hD : 0 ≤ D := by positivity
      constructor
      · apply le_trans _ C.1
        change (1/64:ℝ) ≤ D*(1/(8*n))
        rw [mul_one_div]
        apply (le_div_iff₀ (by positivity)).2
        change n/8 ≤ D at hlo
        linarith
      · apply C.2.trans
        change D*(5/(4*n)+(T.card:ℝ)*c1 + D*(3/n^2)) ≤ 16
        have hi : D ≤ 2*n := hhi
        have hdiag : D*(5/(4*n)) ≤ 5/2 := by
          rw [← mul_div_assoc]
          apply (div_le_iff₀ (by positivity)).2
          linarith
        have hSame : D*((T.card:ℝ)*c1) ≤ 1 := by
          dsimp [D]
          simpa only [pow_two,mul_assoc] using hSameTotal
        have hsquare := pow_le_pow_left₀ hD hi 2
        have hpair : D*(D*(3/n^2)) ≤ 12 := by
          rw [← mul_assoc,← mul_div_assoc]
          apply (div_le_iff₀ (by positivity)).2
          nlinarith only [hsquare]
        linarith only [hdiag,hSame,hpair])
  norm_num at H ⊢
  exact H

#print axioms prime_time_light_continuation_gate

#print axioms prime_time_observation_moments
end
end QuantitativePratt
