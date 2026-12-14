import Suite.FKSSamplingCapacityActualDeficitMix
import Suite.FKSSamplingCapacityUnifiedWidth

namespace FKS
open LeanSuite.SamplingThinning
set_option maxHeartbeats 4000000

private theorem signed_grid_box (D W : ℕ) (hD : 0<D) (hW : 2*D≤2^W)
    (z : ℚ) (hz : denominatorGrid D z) (hz₀ : -1≤z) (hz₂ : z≤2) :
    samplingRationalBitsBox ((2:ℤ)^W) z := by
  obtain ⟨Z,hZ⟩ := hz
  have hDq : (0:ℚ)<D := by exact_mod_cast hD
  have hiD : (0:ℤ)<D := by exact_mod_cast hD
  have hh : 2*(D:ℤ)≤(2:ℤ)^W := by exact_mod_cast hW
  have hZ₁ : -((D:ℤ))≤Z := by
    have H := mul_le_mul_of_nonneg_right hz₀ hDq.le
    rw [hZ,neg_one_mul] at H
    exact_mod_cast H
  have hZ₂ : Z≤2*(D:ℤ) := by
    have H := mul_le_mul_of_nonneg_right hz₂ hDq.le
    rw [hZ] at H
    exact_mod_cast H
  have hEq : z=(Z:ℚ)/(D:ℚ) := (eq_div_iff hDq.ne').mpr hZ
  rw [hEq]
  exact sampling_rat_box_of_ratio Z (D:ℤ) _ hiD.ne'
    ((abs_le.mpr ⟨by omega,hZ₂⟩).trans hh)
    (by rw [abs_of_pos hiD]; omega)

/-- Deficit scans and replayed mixture expressions fit the same polynomial as
the other ordinary stages. The outer basic determinant-grid certificate may
come from a different edge/vertex type than the leaf's contracted graph. -/
theorem sampling_tracked_actual_deficit_mix {V E : Type} [DecidableEq V] [Fintype V]
    [LinearOrder E] [Fintype E] (V₀ E₀ : Type) [Fintype V₀] [Fintype E₀]
    (ed : E→Finset V) (y : E→ℚ) (n d shell D : ℕ) (hn : 2≤n) (hD : 0<D)
    (hDb : (D:ℤ)≤samplingBasicDenominatorBound V₀ E₀) (e₀ : E)
    (hy : ∀ e,denominatorGrid (D*samplingAllRankDen n) (y e)∧0≤y e∧y e≤1) :
    let N := samplingExplicitFuel n
    let B := samplingExplicitBitCap n
    let γ := samplingGammaRat n
    let L : List (SamplingAtom E) := [(1,∅)]
    let W := (2:ℤ)^samplingTrackedOrdinaryWidth n (Fintype.card E₀) (Fintype.card V₀) d shell
    (∀ T∈samplingReducedLawRoots ed y n B e₀ N L, ∀ e,
      ∀ z∈samplingDeficitAmounts y T γ e,samplingRationalBitsBox W z) ∧
    ∀ z∈samplingSeriesAmounts L (samplingDeterministicRun ed y n B e₀ N L),
      samplingRationalBitsBox W z := by
  intro N B γ L W
  let U := samplingTrackedOrdinaryWidth n (Fintype.card E₀) (Fintype.card V₀) d shell
  let G := 2^(B*N)*(D*samplingAllRankDen n*γ.den)
  let a := samplingKappaRat n/(n:ℚ)
  have G0 : 0<G := Nat.mul_pos (by positivity) (Nat.mul_pos
    (Nat.mul_pos hD (sampling_all_rank_den_bound n).1) γ.den_pos)
  obtain ⟨_,hRed,hLast⟩ := sampling_tracked_ordinary_basic_grid V₀ E₀ n d shell D hn hD hDb
  have hGrid : 2*G≤2^U := by
    have hG : G≤a.den*G := Nat.le_mul_of_pos_left _ a.den_pos
    exact (Nat.mul_le_mul (by omega : 2≤2*(n+1)) hG).trans hRed
  have hPow : 2^(B*N)≤2^U :=
    (Nat.le_mul_of_pos_right _ (Nat.mul_pos hD (sampling_all_rank_den_bound n).1)).trans hLast
  have hOne : ∀ p∈L,p=(1,∅) := fun p hp=>List.mem_singleton.mp hp
  have hD0 : ∀ p∈L,dyadic 0 p.1 := by
    intro p hp
    rw [hOne p hp]
    exact ⟨1,by norm_num⟩
  have hUnit : ∀ p∈L,0≤p.1∧p.1≤1 := by
    intro p hp
    rw [hOne p hp]
    norm_num
  have hT : total L=1 := by norm_num [L,total]
  refine ⟨?_,?_⟩
  · intro T hT' e z hz
    have H := sampling_deterministic_actual_deficit_width ed y n B N 0
      (D*samplingAllRankDen n) hn e₀ L hD0 hUnit hT hy T hT' e z hz
    obtain ⟨hg,hz0,hz2⟩ := H
    exact signed_grid_box G U G0 hGrid z (by simpa only [zero_add] using hg) hz0 hz2
  · intro z hz
    obtain ⟨hg,hz0,hz1⟩ := sampling_deterministic_actual_series_width ed y n B N 0 e₀ L hD0 hUnit z hz
    rw [zero_add] at hg
    obtain ⟨Z,hZ⟩ := hg
    have hP : 0<(2:ℤ)^(B*N) := by positivity
    have hPQ : ((2^(B*N):ℕ):ℚ)≠0 := by exact_mod_cast (Nat.pow_pos (by decide : 0<(2:ℕ))).ne'
    change samplingRationalBitsBox ((2:ℤ)^U) z
    apply sampling_box_of_unit_grid ((2:ℤ)^(B*N)) Z _ z hP (by exact_mod_cast hPow) _ hz0 hz1
    simpa only [Int.cast_pow,Int.cast_ofNat,Nat.cast_pow,Nat.cast_ofNat] using (eq_div_iff hPQ).mpr hZ

#print axioms sampling_tracked_actual_deficit_mix
end FKS
