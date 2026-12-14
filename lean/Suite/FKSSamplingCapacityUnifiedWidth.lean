import Suite.FKSSamplingCapacityCommonWidths
import Suite.FKSSamplingGaussianPolynomialWidth
import Suite.FKSSamplingNestedNumericWidth
import Suite.FKSSamplingBasicScanWidth
import Suite.FKSSamplingReducedNumericWidth

namespace FKS
set_option maxHeartbeats 4000000

def samplingWideScanFactor (n : ℕ) : ℕ :=
  2*n+(n+1)+n*(2*n+1)+1000*n^8+31*n^3

theorem sampling_basic_scan_exponent (n D d : ℕ) (hD : 0<D) (hd : D≤2^d) :
    samplingBasicScanBox n D≤2^(samplingWideScanFactor n+d) := by
  have h : samplingBasicScanBox n D≤samplingWideScanFactor n*D := by
    unfold samplingBasicScanBox samplingWideScanFactor
    simp only [Nat.add_mul]
    have h₁ : 2*n≤2*n*D := Nat.le_mul_of_pos_right _ hD
    have h₂ : 1000*n^8≤1000*n^8*D := Nat.le_mul_of_pos_right _ hD
    have h₃ : 31*n^3≤31*n^3*D := Nat.le_mul_of_pos_right _ hD
    have he : D*n*(2*n+1)=n*(2*n+1)*D := by ring
    rw [he, mul_comm D (n+1)]
    exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add h₁ (by rw [Nat.add_mul])) le_rfl) h₂) h₃
  rw [pow_add]
  exact h.trans (Nat.mul_le_mul (Nat.lt_two_pow_self (n:=samplingWideScanFactor n)).le hd)

/-- One polynomial in dimensions and original input grid width. Keep the summands
named so the arithmetic receivers can retain their existing concrete order. -/
def samplingTrackedOrdinaryWidth (n m v d shell : ℕ) : ℕ :=
  let p := d+m*samplingDetGridExponent m v
  let q := p+m*(m+samplingDetGridExponent m (m+v))
  let g := samplingGaussianPolynomialWidth (m+v+1) (m+2) (m+2)
  let s := samplingWideScanFactor n+samplingDetGridExponent m v
  let r := samplingReducedOperationExponent n (samplingDetGridExponent m v)+n+3
  let c := samplingCompressionPivotBits m
  let z := 1+2*(shell+c*((m+1)*(1+samplingExplicitFuel n+n+n*n)+m)+c)
  12*(m+2)*(q+g+2) + s+r+z

theorem sampling_gaussian_width_monotone {r c a R C A : ℕ}
    (hr : r≤R) (hc : c≤C) (ha : a≤A) :
    samplingGaussianPolynomialWidth r c a≤samplingGaussianPolynomialWidth R C A := by
  unfold samplingGaussianPolynomialWidth
  simp only [pow_two]
  apply Nat.add_le_add
  · apply Nat.add_le_add
    · exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.mul_le_mul (by omega) (by omega))) _
    · exact Nat.add_le_add (Nat.mul_le_mul ha ha) (Nat.mul_le_mul (by omega) ha)
  · exact Nat.mul_le_mul (by omega) (Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul (by omega) (by omega)) _) (Nat.add_le_add (Nat.mul_le_mul ha ha) (Nat.mul_le_mul (by omega) ha)))

/-- Numerical form of the ordinary width certificate. The max argument is the
actual preliminary null call's competing state and determinant boxes. -/
theorem sampling_tracked_ordinary_caps (n m v d shell : ℕ) :
    let p := d+m*samplingDetGridExponent m v
    let q := p+m*(m+samplingDetGridExponent m (m+v))
    let g := samplingGaussianPolynomialWidth (m+v+1) (m+2) (m+2)
    let U := samplingTrackedOrdinaryWidth n m v d shell
    let H := max q g
    let P := (H+1)*(m+1)
    let S := 1+2*P
    let T := 1+2*q
    let O := 1+2*((1+T)*(m+1))
    q≤U ∧ 2*p≤U ∧ g≤U ∧ 1+q+S+g≤U ∧
    O+(1+O)≤U ∧ 1+q+O+T≤U ∧
    samplingWideScanFactor n+samplingDetGridExponent m v≤U ∧
    samplingReducedOperationExponent n (samplingDetGridExponent m v)+n+3≤U ∧
    1+2*(shell+samplingCompressionPivotBits m*
      ((m+1)*(1+samplingExplicitFuel n+n+n*n)+m)+samplingCompressionPivotBits m)≤U := by
  intro p q g U H P S T O
  have hq : p≤q := by unfold q; omega
  have hM : H≤q+g := max_le (by omega) (by omega)
  have hP : P≤(m+1)*(q+g+2) := by
    unfold P
    rw [mul_comm]
    exact Nat.mul_le_mul_left _ (by omega)
  let K := q+g+2
  have hK1 : K≤(m+2)*K := Nat.le_mul_of_pos_left K (by omega)
  have hK2 : (m+1)*K≤(m+2)*K := Nat.mul_le_mul_right _ (by omega)
  have hO : O≤1+4*((m+2)*K) := by
    unfold O T
    have h : (1+(1+2*q))*(m+1)≤2*((m+2)*K) := calc
      _ ≤ (2*K)*(m+1) := Nat.mul_le_mul_right _ (by unfold K; omega)
      _ ≤ 2*((m+2)*K) := by rw [Nat.mul_assoc, mul_comm K (m+1)]; exact Nat.mul_le_mul_left _ hK2
    omega
  have hBase : 12*((m+2)*K)=12*(m+2)*(q+g+2) := by unfold K; ring
  have hU : 12*((m+2)*K)≤U := by
    change 12*((m+2)*K)≤_
    rw [hBase]
    dsimp only [U, samplingTrackedOrdinaryWidth]
    exact Nat.le_add_right _ _ |>.trans (Nat.le_add_right _ _) |>.trans (Nat.le_add_right _ _)
  have hPositive : 2≤(m+2)*K := by
    have hh : 2≤K := by unfold K; omega
    exact hh.trans hK1
  have hSmall : q+g+2≤(m+2)*K := hK1
  have hPS : P≤(m+2)*K := hP.trans hK2
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · omega
  · omega
  · omega
  · unfold S; omega
  · omega
  · unfold T; omega
  · dsimp only [U, samplingTrackedOrdinaryWidth]; omega
  · dsimp only [U, samplingTrackedOrdinaryWidth]; omega
  · dsimp only [U, samplingTrackedOrdinaryWidth]; omega
/-- The determinant grid receiver shared by every recursive basic call.
The three boxes cover its plane scan, halving and clipping trace, and
last exact thinning/restoration grid; they do not treat an uninstrumented
machine primitive as an instrumented arithmetic receiver. -/
theorem sampling_tracked_ordinary_basic_grid (V E : Type) [Fintype V] [Fintype E]
    (n d shell D : ℕ) (hn : 2≤n) (hD : 0<D)
    (hDb : (D:ℤ)≤samplingBasicDenominatorBound V E) :
    let U := samplingTrackedOrdinaryWidth n (Fintype.card E) (Fintype.card V) d shell
    let B := samplingExplicitBitCap n
    let N := samplingExplicitFuel n
    let G := 2^(B*N)*(D*samplingAllRankDen n* (samplingGammaRat n).den)
    let a := samplingKappaRat n/(n:ℚ)
    samplingBasicScanBox n D≤2^U ∧ 2*(n+1)*(a.den*G)≤2^U ∧
      2^(B*N)*(D*samplingAllRankDen n)≤2^U := by
  intro U B N G a
  let m := Fintype.card E
  let v := Fintype.card V
  let k := samplingDetGridExponent m v
  obtain ⟨_,_,_,_,_,_,hScan,hRed,_⟩ := sampling_tracked_ordinary_caps n m v d shell
  change samplingReducedOperationExponent n k+n+3≤U at hRed
  have hDk : D≤2^k := by
    exact_mod_cast hDb.trans (sampling_det_grid_numeric_width m v)
  have hPow (i : ℕ) (hi : i≤U) : (2:ℕ)^i≤2^U := Nat.pow_le_pow_right (by decide) hi
  refine ⟨(sampling_basic_scan_exponent n D k hD hDk).trans (hPow _ hScan),?_,?_⟩
  · have hh : 2*(n+1)≤2^(n+3) := by
      rw [show n+3=(n+2)+1 by omega,pow_succ,mul_comm 2]
      exact Nat.mul_le_mul_right _ ((show n+1≤n+2 by omega).trans (Nat.lt_two_pow_self (n:=n+2)).le)
    have H := Nat.mul_le_mul hh (sampling_reduced_numeric_width n D k hn hDk)
    rw [← pow_add] at H
    exact H.trans (hPow _ (by omega))
  · have H := sampling_reduced_numeric_width n D k hn hDk
    have hh : 2^(B*N)*(D*samplingAllRankDen n)≤a.den*G := by
      unfold G
      have J : D*samplingAllRankDen n≤D*samplingAllRankDen n*(samplingGammaRat n).den :=
        Nat.le_mul_of_pos_right _ (samplingGammaRat n).den_pos
      exact (Nat.mul_le_mul_left _ J).trans (Nat.le_mul_of_pos_left _ a.den_pos)
    exact hh.trans (H.trans (hPow _ (by omega)))

/-- Bundle the clone engine and the capacity front/tail under one explicit
width polynomial. Actor dimensions supplied to the ordinary member can be
replaced by any certified larger dimensions separately. -/
def capGridNonadaptiveTrackedWidth (E V : Type) [Fintype E] [Fintype V]
    (n bits cloneEdges cloneVertices : ℕ) : ℕ :=
  capGridTrackedCapacityWidth E V n bits +
  samplingTrackedOrdinaryWidth n cloneEdges cloneVertices (n*(bits+1))
    (capGridCloneBitBudget n (bits+1))

theorem cap_grid_nonadaptive_width_join (E V : Type) [Fintype E] [Fintype V]
    (n bits m v : ℕ) :
    capGridTrackedCapacityWidth E V n bits≤capGridNonadaptiveTrackedWidth E V n bits m v ∧
    samplingTrackedOrdinaryWidth n m v (n*(bits+1)) (capGridCloneBitBudget n (bits+1))≤
      capGridNonadaptiveTrackedWidth E V n bits m v :=
  ⟨Nat.le_add_right _ _,Nat.le_add_left _ _⟩

#print axioms sampling_tracked_ordinary_basic_grid
#print axioms cap_grid_nonadaptive_width_join
end FKS
