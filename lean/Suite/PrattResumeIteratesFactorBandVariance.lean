import Suite.PrattResumePressureDivisorMoments
import Suite.PrattResumePrimeDyadElementaryLower

namespace Pratt
open scoped BigOperators
open Classical
noncomputable section
set_option maxHeartbeats 6000000

def prattFactorBandHits (P : Finset ℕ) (f : ℕ→ℕ) (n : ℕ) : ℕ :=
  (P.filter (fun q=>q∣f n)).card

def prattFactorBandCount (S : Finset ℕ) (f : ℕ→ℕ) (d : ℕ) : ℕ :=
  (S.filter (fun n=>d∣f n)).card

def prattFactorBandMass (P : Finset ℕ) (w : ℕ→ℝ) : ℝ := ∑ q∈P,w q

def prattFactorBandFirstError (S P : Finset ℕ) (f : ℕ→ℕ) (w : ℕ→ℝ) : ℝ :=
  ∑ q∈P, |(prattFactorBandCount S f q:ℝ)-(S.card:ℝ)*w q|

def prattFactorBandPairError (S P : Finset ℕ) (f : ℕ→ℕ) (w : ℕ→ℝ) : ℝ :=
  ∑ q∈P,∑ r∈P, if q=r then 0 else
    |(prattFactorBandCount S f (q*r):ℝ)-(S.card:ℝ)*w q*w r|

theorem pratt_factor_band_sum_hits (S P : Finset ℕ) (f : ℕ→ℕ) :
    (∑ n∈S,(prattFactorBandHits P f n:ℝ))=∑ q∈P,(prattFactorBandCount S f q:ℝ) := by
  unfold prattFactorBandHits prattFactorBandCount
  simp only [Finset.card_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
  exact Finset.sum_comm

/-- Ordered distinct moduli use the true product q*r; the diagonal
uses q, not q². No assertion of stochastic independence is used. -/
theorem pratt_factor_band_sum_squared_hits (S P : Finset ℕ) (f : ℕ→ℕ)
    (hP : ∀ q∈P,q.Prime) :
    (∑ n∈S,(prattFactorBandHits P f n:ℝ)^2) =
      ∑ q∈P,∑ r∈P,(prattFactorBandCount S f (if q=r then q else q*r):ℝ) := by
  let I (q n : ℕ) : ℝ := if q∣f n then 1 else 0
  have hCast (n : ℕ) : (prattFactorBandHits P f n:ℝ)=∑ q∈P,I q n := by
    unfold prattFactorBandHits I
    simp only [Finset.card_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
  simp_rw [hCast,pow_two,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro q hq
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro r hr
  unfold prattFactorBandCount
  simp only [Finset.card_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
  apply Finset.sum_congr rfl
  intro n _
  by_cases he : q=r
  · subst r
    by_cases hd : q∣f n <;> simp [I,hd]
  · have HC : Nat.Coprime q r := (Nat.coprime_primes (hP q hq) (hP r hr)).mpr he
    have hp : q*r∣f n ↔ q∣f n ∧ r∣f n :=
      ⟨fun h=>⟨(dvd_mul_right q r).trans h,(dvd_mul_left r q).trans h⟩,
        fun h=>HC.mul_dvd_of_dvd_of_dvd h.1 h.2⟩
    by_cases hq' : q∣f n <;> by_cases hr' : r∣f n <;> simp [I,he,hp,hq',hr']

/-- Unnormalized Chebyshev input for the actual factor count.
Two explicit L¹ errors are sufficient. They are exactly the first
progression counts and ordered pair progression counts. -/
theorem pratt_factor_band_variance (S P : Finset ℕ) (f : ℕ→ℕ) (w : ℕ→ℝ)
    (hP : ∀ q∈P,q.Prime) (hw : ∀ q∈P,0≤w q) :
    let μ := prattFactorBandMass P w
    (∑ n∈S,((prattFactorBandHits P f n:ℝ)-μ)^2)≤
      (S.card:ℝ)*μ+(1+2*μ)*prattFactorBandFirstError S P f w+prattFactorBandPairError S P f w := by
  dsimp only
  let μ := prattFactorBandMass P w
  let N := (S.card:ℝ)
  let E := prattFactorBandFirstError S P f w
  let F := prattFactorBandPairError S P f w
  let C (q : ℕ) := (prattFactorBandCount S f q:ℝ)
  have hμ : 0≤μ := Finset.sum_nonneg hw
  have HmeanL : N*μ-E≤∑ n∈S,(prattFactorBandHits P f n:ℝ) := by
    rw [pratt_factor_band_sum_hits]
    let e (q : ℕ) := |C q - N*w q|
    have H := Finset.sum_le_sum (s:=P) (f:=fun q=>N*w q-e q) (g:=C) (fun q _=>by
      have HH := neg_abs_le (C q-N*w q)
      change N*w q-|C q-N*w q|≤C q
      linarith only [HH])
    rw [Finset.sum_sub_distrib,←Finset.mul_sum] at H
    exact H
  have HmeanU : (∑ q∈P,C q)≤N*μ+E := by
    let e (q : ℕ) := |C q - N*w q|
    have H := Finset.sum_le_sum (s:=P) (f:=C) (g:=fun q=>N*w q+e q) (fun q _=>by
      have HH := le_abs_self (C q-N*w q)
      change C q≤N*w q+|C q-N*w q|
      linarith only [HH])
    rw [Finset.sum_add_distrib,←Finset.mul_sum] at H
    exact H
  have hPair : (∑ n∈S,(prattFactorBandHits P f n:ℝ)^2)≤N*μ^2+F+(∑ q∈P,C q) := by
    rw [pratt_factor_band_sum_squared_hits S P f hP]
    calc
      _ ≤ ∑ q∈P,∑ r∈P,(N*w q*w r+
          (if q=r then 0 else |C (q*r)-N*w q*w r|)+(if q=r then C q else 0)) := by
        apply Finset.sum_le_sum
        intro q hq
        apply Finset.sum_le_sum
        intro r hr
        by_cases he : q=r
        · subst r
          simp only [if_true,add_zero]
          change C q≤N*w q*w q+C q
          exact le_add_of_nonneg_left (mul_nonneg (mul_nonneg (show 0≤N by unfold N;positivity) (hw q hq)) (hw q hq))
        · simp only [he,if_false,add_zero]
          have HH := le_abs_self (C (q*r)-N*w q*w r)
          change C (q*r)≤_
          linarith only [HH]
      _ = _ := by
        simp only [Finset.sum_add_distrib]
        have hMul : (∑ q∈P,∑ r∈P,(N*w q*w r))=N*μ^2 := by
          calc
            _ = ∑ q∈P,(N*w q)*μ := by
              apply Finset.sum_congr rfl
              intro q _
              unfold μ prattFactorBandMass
              rw [Finset.mul_sum]
            _ = _ := by
              rw [←Finset.sum_mul,←Finset.mul_sum]
              unfold μ prattFactorBandMass
              ring
        have hDiag : (∑ q∈P,∑ r∈P,if q=r then C q else 0)=∑ q∈P,C q := by
          apply Finset.sum_congr rfl
          intro q hq
          rw [Finset.sum_eq_single q]
          · simp
          · intro r _ h; simpa [h.symm]
          · exact fun H=> (H hq).elim
        rw [hMul,hDiag]
        rfl
  have Hshape :
      (∑ n∈S,((prattFactorBandHits P f n:ℝ)-μ)^2) =
        (∑ n∈S,(prattFactorBandHits P f n:ℝ)^2) -
        2*μ*(∑ n∈S,(prattFactorBandHits P f n:ℝ))+N*μ^2 := by
    rw [Finset.mul_sum,←Finset.sum_sub_distrib]
    have he : N*μ^2=∑ _n∈S,μ^2 := by simp [N,nsmul_eq_mul]
    rw [he,←Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun n _=>by ring)
  change (∑ n∈S,((prattFactorBandHits P f n:ℝ)-μ)^2)≤_
  rw [Hshape]
  have HM := mul_le_mul_of_nonneg_left HmeanL (show 0≤2*μ by positivity)
  change _≤N*μ+(1+2*μ)*E+F
  nlinarith only [hPair,HmeanU,HM]

#print axioms pratt_factor_band_variance
end
end Pratt
