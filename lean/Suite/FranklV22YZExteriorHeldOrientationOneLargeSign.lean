import Suite.FranklV22YZExteriorHeldOrientationRates
import Suite.FranklV22YZExteriorHeldOrientationOneSwitch
import Suite.FranklV22YZExteriorHeldOrientationOneLargeJet

namespace FranklV22YZExteriorHistoricalSeed
open Finset Real Set FranklV22YZEndpointGibbs
open scoped BigOperators

theorem actual_held_one_large_nonnegative (k : ℕ) (K : k=4∨k=8) (p : ℝ)
    (P : p∈Icc (1/(k:ℝ)) 1) :
    0≤heldOneLarge k (heldOrientationExponent k) p := by
  let n : ℝ := k
  let q := heldOrientationExponent k
  let a := 1/n
  let s := (q-1)*(n-2)/(n-q)
  let W := fun p : ℝ=>((q-1)*(n-2)-(n-q)*p)/(p*(1-p)*(n-2+p))
  have NN : 3<k := by omega
  have N : 3<n := by dsimp [n]; exact_mod_cast NN
  have N0 : 0<n := by linarith
  have N1 : 0<n-1 := by linarith
  have N2 : 0<n-2 := by linarith
  have R := actual_held_orientation_source_exponent_range k K
  change n/(n-1)<q ∧ q<2 at R
  have G : 0<n-q := by linarith [R.2]
  have A0 : 0<a := one_div_pos.mpr N0
  have A1 : a<1 := (div_lt_iff₀ N0).2 (by linarith)
  have S0 : a≤s := by
    dsimp [s,a]
    apply (div_le_div_iff₀ N0 G).2
    have Q := (div_lt_iff₀ N1).1 R.1
    have T := mul_pos N1 (sub_pos.mpr Q)
    nlinarith only [T]
  have S1 : s≤1 := by
    dsimp [s]
    apply (div_le_iff₀ G).2
    have T := mul_pos N1 (sub_pos.mpr R.2)
    nlinarith only [T]
  have Wplus (x) (P : x∈Ioo a s) : 0≤W x := by
    have X0 := A0.trans P.1
    have X1 := P.2.trans_le S1
    have L := (lt_div_iff₀ G).1 P.2
    apply div_nonneg _ (mul_nonneg (mul_nonneg X0.le (sub_nonneg.mpr X1.le)) (by linarith))
    linarith only [L]
  have Wminus (x) (P : x∈Ioo s 1) : W x≤0 := by
    have X0 := A0.trans_le (S0.trans P.1.le)
    have L := (div_lt_iff₀ G).1 P.1
    apply div_nonpos_of_nonpos_of_nonneg _ (mul_nonneg (mul_nonneg X0.le (sub_nonneg.mpr P.2.le)) (by linarith))
    linarith only [L]
  have U : (1-a)/(n-1)=a := by dsimp [a]; field_simp <;> ring
  have U0 : heldOneLargeSlope n q a=0 := by simp [heldOneLargeSlope,U]
  have E1 : heldOneLarge n q 1=0 := by simp [heldOneLarge,heldOrientationPhi]
  have E0 : heldOneLarge n q a=0 := by
    let x : Fin k→ℝ := fun _=>a
    have X : ∑ i,x i=1 := by simp [x,a,n,N0.ne']
    have Z := held_orientation_simplex_deficit (A:=Fin k) (by simpa using (show 1<k by omega)) x X
    simp only [Fintype.card_fin,x] at Z
    change q*KL (fun _ : Fin k=>a) (fun _=>a)-
      (∑ _ : Fin k,FranklV22YZEarlyCountCurvature.KL a a) =
      ∑ _ : Fin k,heldOrientationPhi q a at Z
    have E : n*heldOrientationPhi q a=0 := by
      unfold KL FranklV22YZEarlyCountCurvature.KL at Z
      simpa [n] using Z.symm
    unfold heldOneLarge
    rw [U]
    linarith only [E]
  have Cont : ContinuousOn (heldOneLarge n q) (Icc a 1) := by
    have C : Continuous (heldOrientationPhi q) := by
      unfold heldOrientationPhi
      have H : Continuous (fun z : ℝ=>(1-z)*log (1-z)) :=
        continuous_mul_log.comp (continuous_const.sub continuous_id)
      have M : Continuous (fun z : ℝ=>(q-1)*(z*log z)) := continuous_const.mul continuous_mul_log
      convert M.sub H using 1
      funext t
      ring
    have V : Continuous (fun z : ℝ=>(1-z)/(n-1)) := (continuous_const.sub continuous_id).div_const _
    exact (C.add (continuous_const.mul (C.comp V))).continuousOn
  have D (z) (Z : z∈Ico a 1) : HasDerivAt (heldOneLarge n q) (heldOneLargeSlope n q z) z :=
    actual_held_one_large_deriv n q z (by linarith) ⟨A0.trans_le Z.1,Z.2⟩
  have DD (z) (Z : z∈Ico a 1) : HasDerivAt (heldOneLargeSlope n q) (W z) z :=
    actual_held_one_large_second_deriv n q z (by linarith) ⟨A0.trans_le Z.1,Z.2⟩
  have L := endpoint_min_of_one_switch_curvature A1 S0 S1 Cont D DD U0 Wplus Wminus p P
  simpa only [E0,E1,min_self] using L

end FranklV22YZExteriorHistoricalSeed
#print axioms FranklV22YZExteriorHistoricalSeed.actual_held_one_large_nonnegative
