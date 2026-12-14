import Suite.FKSSamplingReducedParameterDenWidth
import Suite.FKSSamplingExplicitFuel
import Suite.FKSSamplingFairPolynomialBudget

namespace FKS

/-- One explicit base-two exponent covering the shared reduced-state
grid and the extra factor from the halving scalar. It is polynomial
in the certified fuel and exponent budget, in n, and in the input
grid bits. -/
def samplingReducedOperationExponent (n d : ℕ) : ℕ :=
  samplingExplicitBitCap n*samplingExplicitFuel n+d+2*(n+1)*(n+1)+
    2*(samplingProgressScaleRat.den.log2+1)+4+2*n*(samplingProgressExponent+1)

theorem sampling_reduced_numeric_width (n D d : ℕ) (hn : 2≤n) (hD : D≤2^d) :
    let B := samplingExplicitBitCap n
    let N := samplingExplicitFuel n
    let γ := samplingGammaRat n
    let a := samplingKappaRat n/(n:ℚ)
    let G := 2^(B*N)*(D*samplingAllRankDen n*γ.den)
    a.den*G≤2^samplingReducedOperationExponent n d := by
  intro B N γ a G
  let c := samplingProgressScaleRat.den.log2+1
  let p := samplingProgressExponent+1
  have hC : samplingProgressScaleRat.den≤2^c :=
    ((Nat.log2_lt samplingProgressScaleRat.den_pos.ne').mp (by unfold c; omega)).le
  have hN : n^p≤2^(n*p) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left (Nat.lt_two_pow_self (n:=n)).le p
  have hg : γ.den≤2^(c+3+n*p) := by
    calc
      _ ≤ samplingProgressScaleRat.den*(8*n^p) := (sampling_reduced_parameter_den_width n hn).1
      _ ≤ 2^c*(8*2^(n*p)) := Nat.mul_le_mul hC (Nat.mul_le_mul_left 8 hN)
      _ = _ := by simp only [pow_add,Nat.mul_assoc]; rfl
  have ha : a.den≤2^(c+1+n*p) := by
    calc
      _ ≤ samplingProgressScaleRat.den*(2*n^p) := (sampling_reduced_parameter_den_width n hn).2
      _ ≤ 2^c*(2*2^(n*p)) := Nat.mul_le_mul hC (Nat.mul_le_mul_left 2 hN)
      _ = _ := by simp only [pow_add,pow_one,Nat.mul_assoc]
  have hR : samplingAllRankDen n≤2^(2*(n+1)*(n+1)) := sampling_all_rank_den_pow_two n
  have hadd (b n d c k : ℕ) :
      b+d+2*(n+1)*(n+1)+2*c+4+2*k =
        (c+1+k)+(b+(d+2*(n+1)*(n+1)+(c+3+k))) := by ring
  have hExp : samplingReducedOperationExponent n d=
      (c+1+n*p)+(B*N+(d+2*(n+1)*(n+1)+(c+3+n*p))) := by
    change B*N+d+2*(n+1)*(n+1)+2*c+4+2*n*p=_
    simpa only [Nat.mul_assoc] using hadd (B*N) n d c (n*p)
  calc
    _ ≤ 2^(c+1+n*p)*(2^(B*N)*(2^d*2^(2*(n+1)*(n+1))*2^(c+3+n*p))) :=
      Nat.mul_le_mul ha (Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul hD hR) hg))
    _ = _ := by
      rw [hExp]
      simp only [pow_add,Nat.mul_assoc]

#print axioms sampling_reduced_numeric_width
end FKS
