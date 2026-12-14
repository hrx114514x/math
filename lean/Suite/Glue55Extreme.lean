import Suite.Glue55ExtremeSupport
import Suite.Glue55ExtremeCert
import Suite.Glue55ExtremeRational

namespace LeanSuite.Glue55
open scoped Matrix ComplexOrder BigOperators
set_option maxHeartbeats 0
set_option maxRecDepth 6000

noncomputable def XC : Matrix A25 A25 ℂ := X.map cq
noncomputable def UC : Matrix A25 A9 ℂ := UQ.map cq
noncomputable def KC : Matrix A16 A25 ℂ := KQ.map cq
noncomputable def WC : Matrix A9 A25 ℂ := WQ.map cq

theorem UC_real (i : A25) (j : A9) : UC i j = (UZ i j : ℂ) := by
  change (((UZ i j : ℤ) : ℚ) : ℂ) = _
  exact Rat.cast_intCast _
theorem KC_real (i : A16) (j : A25) : KC i j = (KZ i j : ℂ) := by
  change (((KZ i j : ℤ) : ℚ) : ℂ) = _
  exact Rat.cast_intCast _
theorem UC_conj : UCᴴ = UCᵀ := by
  ext i j
  simp [UC_real, Matrix.conjTranspose_apply, Matrix.transpose_apply]
theorem WC_conj : WCᴴ = WQᵀ.map cq := by
  exact (cast_transpose WQ).symm

theorem supported_XC : (UC*WC)*XC=XC := by
  simpa only [XC,UC,WC,Matrix.map_mul] using
    congrArg (fun M : Matrix A25 A25 ℚ => M.map cq) supported_XQ

theorem kernel_XPC : KC * ptLeft XC=0 := by
  rw [show ptLeft XC = XP.map cq from pt_map]
  change KQ.map cq * XP.map cq = 0
  rw [← Matrix.map_mul, kernel_XPQ]
  ext i j; simp

noncomputable def compress (Y : Matrix A25 A25 ℂ) : Matrix A9 A9 ℂ := WC * Y * WCᴴ

theorem anchor_XC : compress XC 0 0 = 1/25 := by
  rw [compress, WC_conj]
  change ((WQ.map cq * X.map cq) * WQᵀ.map cq) 0 0 = _
  rw [← Matrix.map_mul, ← Matrix.map_mul]
  change cq ((WQ * X * WQᵀ) 0 0) = _
  rw [anchor_XQ]
  norm_num [cq]

theorem diag_XC : XC 0 0 = 25 := by
  change cq (X 0 0) = _
  simp [diag_XQ]

noncomputable def liftH (H : Matrix A9 A9 ℂ) : Matrix A25 A25 ℂ :=
  UC * H * UCᵀ

noncomputable def vecH (H : Matrix A9 A9 ℂ) : HIdx → ℂ := fun t => H t.1 t.2

theorem lift_entry (H : Matrix A9 A9 ℂ) (a b : A25) :
    liftH H a b = ∑ t : HIdx, (UC a t.1 * UC b t.2) * H t.1 t.2 := by
  simp only [liftH, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul,
    Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun s _ => ?_
  ring

theorem cert_action (H : Matrix A9 A9 ℂ) (i : HIdx) :
    (certC *ᵥ vecH H) i =
      if anchorRow i then H 0 0 else (KC * ptLeft (liftH H)) (selected i).1 (selected i).2 := by
  classical
  by_cases hi : anchorRow i
  · simp [Matrix.mulVec, dotProduct, certC, certZ, hi, vecH, ite_mul]
  rw [if_neg hi]
  change (∑ t : HIdx, certC i t * H t.1 t.2) = _
  calc
    _ = ∑ t : HIdx, (∑ j : A25, KC (selected i).1 j *
        (UC (entry j (selected i).2) t.1 * UC (entry (selected i).2 j) t.2)) *
        H t.1 t.2 := by
      refine Finset.sum_congr rfl fun t _ => ?_
      simp only [certC, RingHom.mapMatrix_apply, Matrix.map_apply, certZ, if_neg hi,
        map_sum, map_mul, UC_real, KC_real]
      rfl
    _ = _ := by
      simp only [Finset.sum_mul]
      rw [Finset.sum_comm, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun j _ => ?_
      change _ = KC (selected i).1 j *
        liftH H (entry j (selected i).2) (entry (selected i).2 j)
      rw [lift_entry, Finset.mul_sum]
      exact Finset.sum_congr rfl fun t _ => mul_assoc _ _ _

theorem same_anchor_same_matrix (H J : Matrix A9 A9 ℂ)
    (hH : KC * ptLeft (liftH H) = 0) (hJ : KC * ptLeft (liftH J) = 0)
    (h0 : H 0 0 = J 0 0) : H = J := by
  have hv : certC *ᵥ vecH H = certC *ᵥ vecH J := by
    funext i
    rw [cert_action, cert_action,hH,hJ]
    simp [h0]
  have he := cert_injective hv
  ext a b
  exact congrFun he (a,b)

theorem lift_smul (c : ℂ) (H : Matrix A9 A9 ℂ) : liftH (c • H) = c • liftH H := by
  simp [liftH, Matrix.mul_smul, Matrix.smul_mul]

/-- In the PPT cone, each positive summand of the supplied operator is a
nonnegative real multiple of it. Thus it generates an extreme ray. -/
theorem supplied_gluing_extreme_ray
    (Y Z : Matrix A25 A25 ℂ) (h : Y+Z=XC)
    (hY : Y.PosSemidef) (hZ : Z.PosSemidef)
    (hYP : (ptLeft Y).PosSemidef) (hZP : (ptLeft Z).PosSemidef) :
    ∃ r : ℝ, 0 ≤ r ∧ Y = (r : ℂ) • XC := by
  have hyLift : liftH (compress Y) = Y := by
    rw [liftH, ← UC_conj]
    exact psd_summand_compression hY hZ UC WC (by rw [h,supported_XC])
  have hX : XC.PosSemidef := supplied_gluing_PPT_birank_and_local_rank.1
  have hxLift : liftH (compress XC) = XC := by
    rw [liftH, ← UC_conj]
    exact psd_summand_compression hX Matrix.PosSemidef.zero UC WC
      (by rw [add_zero,supported_XC])
  have hyKer : KC * ptLeft Y = 0 := by
    apply psd_summand_left_zero hYP hZP
    rw [← ptLinear_add, h, kernel_XPC]
  let c : ℂ := 25 * compress Y 0 0
  have hh : compress Y = c • compress XC := by
    apply same_anchor_same_matrix
    · rw [hyLift,hyKer]
    · rw [lift_smul,hxLift,ptLinear_smul,Matrix.mul_smul,kernel_XPC,smul_zero]
    · change _ = c * compress XC 0 0
      rw [anchor_XC]
      dsimp [c]
      ring
  have hy : Y = c • XC := by
    rw [← hyLift,hh,lift_smul,hxLift]
  have hd : Y 0 0 = c * 25 := by
    rw [hy, Matrix.smul_apply, smul_eq_mul, diag_XC]
  have nonneg : 0 ≤ c * 25 := by
    rw [← hd]
    let v : A25 → ℂ := Pi.single (0 : A25) (1 : ℂ)
    have hv : star v = v := by
      funext j
      by_cases hj : j = 0 <;> simp [v, Pi.single_apply, hj]
    have hp := hY.2 v
    rw [hv] at hp
    simpa only [v, Matrix.mulVec_single_one, single_one_dotProduct, Matrix.transpose_apply] using hp
  have hn := Complex.nonneg_iff.mp nonneg
  have im0 : c.im = 0 := by
    have h0 := hn.2
    norm_num [Complex.mul_im] at h0
    linarith
  have hre : 0 ≤ c.re := by
    have h0 := hn.1
    norm_num [Complex.mul_re] at h0
    linarith
  have hc : (c.re : ℂ) = c := by
    apply Complex.ext <;> simp [im0]
  exact ⟨c.re,hre,by simpa only [hc] using hy⟩

#print axioms supplied_gluing_extreme_ray
end LeanSuite.Glue55
