import Suite.PrattResumeIteratesFactorBandVariance

namespace Pratt
open scoped BigOperators
open Classical
noncomputable section
set_option maxHeartbeats 5500000

def prattFactorBandFew (S P : Finset ℕ) (f : ℕ→ℕ) (k : ℕ) : Finset ℕ :=
  S.filter (fun n=>prattFactorBandHits P f n<k)

theorem pratt_factor_band_chebyshev (S P : Finset ℕ) (f : ℕ→ℕ) (w : ℕ→ℝ)
    (hP : ∀ q∈P,q.Prime) (hw : ∀ q∈P,0≤w q) (k : ℕ)
    (hk : (k:ℝ)≤prattFactorBandMass P w) :
    let μ := prattFactorBandMass P w
    (μ-(k:ℝ))^2*((prattFactorBandFew S P f k).card:ℝ) ≤
      (S.card:ℝ)*μ+(1+2*μ)*prattFactorBandFirstError S P f w+prattFactorBandPairError S P f w := by
  dsimp only
  let μ := prattFactorBandMass P w
  let F := prattFactorBandFew S P f k
  have H : (μ-(k:ℝ))^2*(F.card:ℝ)≤
      ∑ n∈S,((prattFactorBandHits P f n:ℝ)-μ)^2 := by
    calc
      _ = ∑ _n∈F,(μ-(k:ℝ))^2 := by
        rw [Finset.sum_const,nsmul_eq_mul,mul_comm]
      _ ≤ ∑ n∈F,((prattFactorBandHits P f n:ℝ)-μ)^2 := by
        apply Finset.sum_le_sum
        intro n hn
        have HH : (prattFactorBandHits P f n:ℝ)≤k := by
          exact_mod_cast (Finset.mem_filter.mp hn).2.le
        have HH' : (μ-(k:ℝ))^2≤(μ-(prattFactorBandHits P f n:ℝ))^2 :=
          pow_le_pow_left₀ (sub_nonneg.mpr hk) (by linarith) _
        convert HH' using 1 <;> ring
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun n _ _=>sq_nonneg _)
  exact H.trans (pratt_factor_band_variance S P f w hP hw)

/-- Exact individual progression model for integer dyads: endpoint
rounding contributes at most one to each first or pair count. -/
theorem pratt_factor_band_integer_dyad_count (M d : ℕ) (hd : 0<d) :
    prattFactorBandCount (Finset.Ioc M (2*M)) id d=2*M/d-M/d := by
  let A := (Finset.Icc 1 (2*M)).filter (fun n=>d∣n)
  let B := (Finset.Icc 1 M).filter (fun n=>d∣n)
  have hS : B⊆A := by
    intro n hn
    obtain ⟨hb,hdvd⟩ := Finset.mem_filter.mp hn
    obtain ⟨h1,hM⟩ := Finset.mem_Icc.mp hb
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨h1,by omega⟩,hdvd⟩
  have hEq : (Finset.Ioc M (2*M)).filter (fun n=>d∣id n)=A \ B := by
    ext n
    simp only [Finset.mem_filter,Finset.mem_Ioc,Finset.mem_sdiff,A,B,Finset.mem_Icc,id_eq]
    constructor
    · rintro ⟨⟨h₁,h₂⟩,h₃⟩
      exact ⟨⟨⟨by omega,h₂⟩,h₃⟩,fun H=>by omega⟩
    · rintro ⟨⟨⟨h₁,h₂⟩,hD⟩,h₃⟩
      refine ⟨⟨?_,h₂⟩,hD⟩
      exact lt_of_not_ge (fun hh=>h₃ ⟨⟨h₁,hh⟩,hD⟩)
  unfold prattFactorBandCount
  rw [hEq,Finset.card_sdiff hS]
  unfold A B
  rw [pratt_card_positive_multiples_eq _ _ hd,pratt_card_positive_multiples_eq _ _ hd]

theorem pratt_factor_band_integer_dyad_error (M d : ℕ) (hd : 0<d) :
    |(prattFactorBandCount (Finset.Ioc M (2*M)) id d:ℝ)-(M:ℝ)*(1/(d:ℝ))|≤1 := by
  rw [pratt_factor_band_integer_dyad_count M d hd]
  have hM : M/d≤2*M/d := Nat.div_le_div_right (by omega)
  rw [Nat.cast_sub hM]
  have hdR : (0:ℝ)<d := by exact_mod_cast hd
  have hdR' : (d:ℝ)≠0 := hdR.ne'
  have H₁ : (((2*M)/d:ℕ):ℝ)≤(2*(M:ℝ))/(d:ℝ) := by
    apply (le_div_iff₀ hdR).mpr
    exact_mod_cast Nat.div_mul_le_self (2*M) d
  have H₁' : (2*(M:ℝ))/(d:ℝ) < (((2*M)/d:ℕ):ℝ)+1 := by
    apply (div_lt_iff₀ hdR).mpr
    have h : 2*M<(2*M/d+1)*d := by
      have HH := Nat.div_add_mod (2*M) d
      have HM := Nat.mod_lt (2*M) hd
      rw [Nat.add_mul,one_mul]
      rw [Nat.mul_comm d _] at HH
      omega
    exact_mod_cast h
  have H₂ : ((M/d:ℕ):ℝ)≤(M:ℝ)/(d:ℝ) := by
    apply (le_div_iff₀ hdR).mpr
    exact_mod_cast Nat.div_mul_le_self M d
  have H₂' : (M:ℝ)/(d:ℝ)<((M/d:ℕ):ℝ)+1 := by
    apply (div_lt_iff₀ hdR).mpr
    have h : M<(M/d+1)*d := by
      have HH := Nat.div_add_mod M d
      have HM := Nat.mod_lt M hd
      rw [Nat.add_mul,one_mul]
      rw [Nat.mul_comm d _] at HH
      omega
    exact_mod_cast h
  have he : (2*(M:ℝ))/(d:ℝ)=2*((M:ℝ)/(d:ℝ)) := by ring
  rw [he] at H₁ H₁'
  rw [mul_one_div]
  exact abs_le.mpr ⟨by linarith only [H₁',H₂],by linarith only [H₁,H₂']⟩

/-- Explicit exceptional count for integer factor acquisition without
introducing a probabilistic independence premise. -/
theorem pratt_factor_band_integer_dyad_few_count (M k : ℕ) (P : Finset ℕ)
    (hP : ∀ p∈P,p.Prime) (hk : (k:ℝ)≤∑ p∈P,1/(p:ℝ)) :
    let μ := ∑ p∈P,1/(p:ℝ)
    (μ-(k:ℝ))^2*((prattFactorBandFew (Finset.Ioc M (2*M)) P id k).card:ℝ)≤
      (M:ℝ)*μ+(1+2*μ)*(P.card:ℝ)+(P.card:ℝ)^2 := by
  dsimp only
  let S := Finset.Ioc M (2*M)
  let V (d : ℕ) : ℝ := 1/(d:ℝ)
  let μ := prattFactorBandMass P V
  have hμ : 0≤μ := Finset.sum_nonneg (fun _ _=>by positivity)
  have hc : S.card=M := by unfold S; rw [Nat.card_Ioc]; omega
  have F := pratt_factor_band_chebyshev S P id V hP (fun _ _=>by positivity) k hk
  have hE : prattFactorBandFirstError S P id V≤(P.card:ℝ) := by
    unfold prattFactorBandFirstError
    rw [hc]
    have H := Finset.sum_le_sum (s:=P) (fun q hq=>pratt_factor_band_integer_dyad_error M q (hP q hq).pos)
    simpa only [Finset.sum_const,nsmul_eq_mul,mul_one] using H
  have hJ : prattFactorBandPairError S P id V≤(P.card:ℝ)^2 := by
    unfold prattFactorBandPairError
    rw [hc,pow_two]
    have H :
      (∑ q∈P,∑ r∈P, if q=r then 0 else
        |(prattFactorBandCount S id (q*r):ℝ)-(M:ℝ)*V q*V r|)≤∑ _q∈P,∑ _r∈P,(1:ℝ) := by
      apply Finset.sum_le_sum
      intro q hq
      apply Finset.sum_le_sum
      intro r hr
      split
      · norm_num
      · have HH := pratt_factor_band_integer_dyad_error M (q*r) (Nat.mul_pos (hP q hq).pos (hP r hr).pos)
        have he : (M:ℝ)*V q*V r=(M:ℝ)*(1/((q*r:ℕ):ℝ)) := by
          push_cast
          unfold V
          ring
        rw [he]
        exact HH
    simpa using H
  rw [hc] at F
  exact F.trans (add_le_add (add_le_add_left (mul_le_mul_of_nonneg_left hE (by positivity)) _) hJ)

#print axioms pratt_factor_band_chebyshev
#print axioms pratt_factor_band_integer_dyad_few_count
end
end Pratt
