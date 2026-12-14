import Suite.FranklV22YZB18ActualCountEnvelope
import Suite.FranklV22YZB18CountSupport
import Suite.FranklV22YZB18EntropyTowers
import Suite.FranklV22YZB18PhysicalDisplacement

namespace FranklV22YZB18CalibratedCountEndpoints
open Real Set Finset
open FranklV22YZLateB18CountInterface (avg avg_sub edge actual_fine_count_interval)
open FranklV22YZB18LiteralIdentity (K0 W)
open FranklV22YZB18SlopePrice (Da)
open FranklV22YZB18ActualCountEnvelope (φ)
open FranklV22YZB18CountConvexity (original_W_quadratic_support)
open FranklV22YZEarlyCountCurvature (KL)
open FranklV22YZLateS30LiteralPrefix (commonLaw)
open FranklV22YZB18EntropyTowers (avg_const)
open FranklV10MaskedConstants (bitEntropy)

noncomputable def calibration (m q : ℝ) := 2*m*q/(m+q)
noncomputable def ellAt (m q : ℝ) := deriv (K0 0) (calibration m q)

theorem calibration_legal {m q : ℝ} (M : m∈Ioo (0:ℝ) 1) (Q : q∈Ioo (0:ℝ) 1) :
    calibration m q∈Ioo (0:ℝ) 1 := by
  have H : 0<m+q := add_pos M.1 Q.1
  unfold calibration
  refine ⟨div_pos (mul_pos (mul_pos (by norm_num) M.1) Q.1) H,(div_lt_one H).mpr ?_⟩
  have X := mul_lt_mul_of_pos_left Q.2 M.1
  have Y := mul_lt_mul_of_pos_left M.2 Q.1
  nlinarith only [X,Y]

theorem actual_calibrated_zero_count (m q t : ℝ)
    (M : m∈Ioo (0:ℝ) 1) (Q : q∈Ioo (0:ℝ) 1) (T : t∈Icc (0:ℝ) 1) :
    W (ellAt m q) 0 (calibration m q)=φ (ellAt m q) 0 ∧
    2*Da*(t-calibration m q)^2 ≤ W (ellAt m q) 0 t-φ (ellAt m q) 0 := by
  let τ := calibration m q
  let ell := ellAt m q
  have U : τ∈Ioo (0:ℝ) 1 := calibration_legal M Q
  have A : 0≤Da := sub_nonneg.mpr FranklV22YZLateS30RawAccount.sourceA_above_weighted_trigger
  have DK := FranklV22YZB18CountConvexity.W_first
    (ell:=0) (p:=0) (t:=τ) (by norm_num) (by simpa using U)
  have K : HasDerivAt (K0 0) (deriv (K0 0) τ) τ := by
    have H : HasDerivAt (K0 0) (FranklV22YZB18CountConvexity.first 0 0 τ) τ := by
      have F : W 0 0=K0 0 := by funext s; simp [W]
      simpa only [F] using DK
    rwa [H.deriv]
  have E : HasDerivAt (W ell 0) 0 τ := by
    have H := K.sub ((hasDerivAt_id τ).const_mul ell)
    have ee : deriv (K0 0) τ-ell=0 := by unfold ell ellAt τ; ring
    simpa only [W,mul_one,ee] using H
  have WQ (s : ℝ) (S : s∈Icc (0:ℝ) 1) :
      W ell 0 τ+2*Da*(s-τ)^2≤W ell 0 s := by
    have H := original_W_quadratic_support (ell:=ell) (p:=0) (τ:=τ) (t:=s)
      (by norm_num) (by simpa using U) (by simpa using S)
    simpa only [E.deriv,zero_mul,add_zero,sub_zero,div_one] using H
  have P : φ ell 0=W ell 0 τ := by
    unfold φ
    have e0 : edge 0=0 := by norm_num [edge]
    rw [e0,sub_zero]
    apply IsLeast.csInf_eq
    refine ⟨⟨τ,⟨U.1.le,U.2.le⟩,rfl⟩,?_⟩
    rintro v ⟨s,S,rfl⟩
    have H := WQ s S
    have Z : 0≤2*Da*(s-τ)^2 := by positivity
    linarith only [H,Z]
  refine ⟨P.symm,?_⟩
  rw [P]
  linarith only [WQ t T]

theorem actual_calibrated_one_count (ell : ℝ) : W ell 1 0=0 ∧ φ ell 1=0 := by
  have H : W ell 1 0=0 := by
    unfold W K0 bitEntropy FranklV10Coupling.entropyTerm
    simp
  have E : Icc (edge 1) (0:ℝ)={0} := by
    rw [show edge 1=0 by norm_num [edge],Set.Icc_self]
  refine ⟨H,?_⟩
  unfold φ
  rw [sub_self,E,Set.image_singleton,csInf_singleton,H]

/-- Exact conditional count receipt endpoint branches. The comparison is valid
with the true calibrated optimizer even when the support has zero-probability
fine cells incompatible with the coarse endpoint. -/
theorem actual_calibrated_count_endpoint_receipt {I J : Type*} [Fintype I] [Fintype J]
    (law : I→ℝ) (receipt : I→J) (defaultPair : I) (j : J)
    (x y : I→ℝ) (A : ∀ i,0≤law i) (N : ∑ i,law i=1)
    (X : ∀ i,x i∈Icc (0:ℝ) 1) (Y : ∀ i,y i∈Icc (0:ℝ) 1)
    (m q : ℝ) (M : m∈Ioo (0:ℝ) 1) (Q : q∈Ioo (0:ℝ) 1) :
    let a := commonLaw law receipt defaultPair j
    let p := fun i=>x i*y i
    let b := avg a p
    let t := avg a (fun i=>x i+y i-2*p i)
    let G := avg a (fun i=>KL (p i) b)
    b=0 ∨ b=1 →
    G=0 ∧ ∃ τ∈Icc (edge b) (1-b), W (ellAt m q) b τ=φ (ellAt m q) b ∧
      2*Da*((t-τ)^2/(1-b)) ≤ W (ellAt m q) b t-φ (ellAt m q) b := by
  dsimp only
  intro E
  let a := commonLaw law receipt defaultPair j
  let p := fun i=>x i*y i
  let b := avg a p
  let t := avg a (fun i=>x i+y i-2*p i)
  let G := avg a (fun i=>KL (p i) b)
  change b=0 ∨ b=1 at E
  change G=0 ∧ ∃ τ∈Icc (edge b) (1-b), W (ellAt m q) b τ=φ (ellAt m q) b ∧
    2*Da*((t-τ)^2/(1-b)) ≤ W (ellAt m q) b t-φ (ellAt m q) b
  obtain ⟨_,_,H0,H1,_,_⟩ := FranklV22YZLateS30LiteralPrefix.common_law_exact_factor law receipt defaultPair A N
  have N1 : ∑ i,a i=1 := H1 j
  have D : ∀ i,0<a i→FranklV22YZLateS30RawPayments.bernSupport (p i) b :=
    (FranklV22YZB18PhysicalDisplacement.actual_count_receipt_displacement law receipt defaultPair j x y A N X Y).1
  have T : t∈Icc (0:ℝ) (1-b) := by
    have E' (i : I) := actual_fine_count_interval (X i) (Y i)
    have T0 (i : I) : 0≤x i+y i-2*p i := by
      have F1 := mul_nonneg (X i).1 (sub_nonneg.mpr (Y i).2)
      have F2 := mul_nonneg (Y i).1 (sub_nonneg.mpr (X i).2)
      unfold p
      nlinarith only [F1,F2]
    refine ⟨Finset.sum_nonneg (fun i _=>mul_nonneg (H0 j i) (T0 i)),?_⟩
    have V : t≤avg a (fun i=>1-p i) :=
      Finset.sum_le_sum (fun i _=>mul_le_mul_of_nonneg_left (E' i).2 (H0 j i))
    rwa [avg_sub,avg_const,N1,one_mul] at V
  have ExistsSupport : ∀ i,0<a i→p i=b := by
    intro i I0
    have Pi : p i∈Icc (0:ℝ) 1 := ⟨mul_nonneg (X i).1 (Y i).1,
      (mul_le_mul_of_nonneg_left (Y i).2 (X i).1).trans (by simpa using (X i).2)⟩
    rcases E with B|B
    · rw [B]
      exact le_antisymm (le_of_not_gt (fun H=>not_lt_of_ge B.le ((D i I0).1 H))) Pi.1
    · rw [B]
      exact le_antisymm Pi.2 (le_of_not_gt (fun H=>not_lt_of_ge B.ge ((D i I0).2 H)))
  have Zero : G=0 := by
    apply Finset.sum_eq_zero
    intro i _
    rcases (H0 j i).eq_or_lt with Z|Z
    · change a i*KL (p i) b=0
      change 0=a i at Z
      rw [←Z,zero_mul]
    · change a i*KL (p i) b=0
      simp [ExistsSupport i Z,KL]
  refine ⟨Zero,?_⟩
  rcases E with B|B
  · rw [B] at T ⊢
    have V := actual_calibrated_zero_count m q t M Q (by simpa using T)
    have T0 := calibration_legal M Q
    refine ⟨calibration m q,⟨?_,by simpa using T0.2.le⟩,V.1,?_⟩
    · simpa [edge] using T0.1.le
    · simpa using V.2
  · rw [B,sub_self] at T ⊢
    have t0 := le_antisymm T.2 T.1
    have E0 : edge 1=0 := by norm_num [edge]
    have H := actual_calibrated_one_count (ellAt m q)
    rw [t0,E0]
    exact ⟨0,⟨le_rfl,le_rfl⟩,H.1.trans H.2.symm,by simp [H.1,H.2]⟩

end FranklV22YZB18CalibratedCountEndpoints
#print axioms FranklV22YZB18CalibratedCountEndpoints.actual_calibrated_zero_count
#print axioms FranklV22YZB18CalibratedCountEndpoints.actual_calibrated_one_count
#print axioms FranklV22YZB18CalibratedCountEndpoints.actual_calibrated_count_endpoint_receipt

