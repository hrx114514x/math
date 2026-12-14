import Suite.PPTV23SourceLateLeadingPSD
import Suite.PPTV23UniformReadoutTrace
import Suite.PPTV23NonsepEntryOpen

namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators ComplexOrder
noncomputable section
variable {n leaves : ℕ} {A : Type} [Fintype A] [DecidableEq A] [Nonempty A]
local notation "W" => sourceWalkVertex n leaves
local notation "I" => Fin (n+1)
local notation "M" => Matrix A A ℂ
local notation "L" => M→ₗ[ℂ]M
local notation "C" => Matrix (A×A) (A×A) ℂ
local notation "J" => PPTChoi.choi

theorem source_late_nonEB_from_radius (K : ℕ) (hk : 0<K)
    (F R : L) (fu : F 1=1) (ru : R 1=1)
    (ft : ∀ X,(F X).trace=X.trace) (rt : ∀ X,(R X).trace=X.trace)
    (fp : (J F).PosSemidef) (rp : (J R).PosSemidef)
    (ε : ℝ) (ep : 0<ε)
    (near : ∀ Z : C,(∀ p q,‖Z p q-J (mapPower0 F (n/K)) p q‖<ε) → ¬productSeparable Z) :
    ∀ (δ μ ν d c t : ℝ),0<δ → 0<μ → 0≤ν → 0<c → 0<t →
      0<leaves → 2*δ+(leaves:ℝ)*μ≤c → μ+ν≤c →
      let q : W→W→ℝ := sourceWalkRate δ μ ν
      let G : W→W→L := sourceWalkChannel K F R
      let v := Real.exp (-(c*t))*((δ*t)^n/(n.factorial:ℝ))
      totalContinuousMass q c t (.inl (0:I)) (.inl (Fin.last n)) < v*(1+ε/(Fintype.card A:ℝ)) →
      ¬productSeparable (J (reversibleReadout q G d t (.inl (0:I)) (.inl (Fin.last n)))) := by
  intro δ μ ν d c t hd hm hn hc ht hl cu cv
  dsimp only
  intro mass
  let q : W→W→ℝ := sourceWalkRate δ μ ν
  let G : W→W→L := sourceWalkChannel K F R
  let i : W := .inl (0:I)
  let j : W := .inl (Fin.last n)
  let v : ℝ := Real.exp (-(c*t))*((δ*t)^n/(n.factorial:ℝ))
  let X := J (reversibleReadout q G d t i j)
  let Y := J (mapPower0 F (n/K))
  let T := v⁻¹•X
  have vp : 0<v := by dsimp [v]; positivity
  have atom : (X-v•Y).PosSemidef :=
    source_late_subtract_shortest_psd K hk F R fu ru ft rt fp rp δ μ ν d c t hd hm hn hc ht hl cu cv
  have E : (T-Y).PosSemidef := by
    have p := LeanSuite.GlueV10.real_smul_psd (v⁻¹) (inv_nonneg.mpr vp.le) atom
    change (v⁻¹•(X-v•Y)).PosSemidef at p
    simpa only [smul_sub,smul_smul,inv_mul_cancel₀ vp.ne',one_smul] using p
  have qp := sourceWalkRate_nonneg (n:=n) (leaves:=leaves) δ μ ν hd.le hm.le hn
  have hu (u : W) : sourceExitRate q u≤c := by
    cases u with
    | inl u => exact (sourceWalk_main_exit_le δ μ ν hd.le u).trans cu
    | inr u => dsimp only [q]; rw [sourceWalk_leaf_exit]; exact cv
  have props (i j : W) := sourceWalk_channel_properties K F R fu ru ft rt fp rp i j
  have Xtr : X.trace.re=(Fintype.card A:ℝ)*totalContinuousMass q c t i j :=
    reversibleReadout_trace_actual q G d c t hc ht.le qp hu (fun i j => (props i j).2.1) i j
  have Ytr : Y.trace.re=Fintype.card A := by
    unfold Y
    rw [choi_trace_tp_actual _ (mapPower0_unital_tp F fu ft (n/K)).2]
    simp
  have cardp : 0<(Fintype.card A:ℝ) := by positivity
  have atr : (T-Y).trace.re<ε := by
    unfold T
    change (((v⁻¹:ℝ):ℂ)•X-Y).trace.re<ε
    rw [Matrix.trace_sub,Matrix.trace_smul,Complex.sub_re,smul_eq_mul,Complex.mul_re,Complex.ofReal_re,
      Complex.ofReal_im,zero_mul,sub_zero,Xtr,Ytr]
    have mass' : totalContinuousMass q c t i j < v*(1+ε/(Fintype.card A:ℝ)) := mass
    have res := mul_lt_mul_of_pos_left mass' (mul_pos (inv_pos.mpr vp) cardp)
    have ee : v⁻¹*(Fintype.card A:ℝ)*(v*(1+ε/(Fintype.card A:ℝ)))=ε+(Fintype.card A:ℝ) := by
      field_simp
      ring
    rw [ee] at res
    linarith [res]
  intro sep
  apply near T _ (productSeparable_nonneg_smul _ sep _ (inv_nonneg.mpr vp.le))
  intro p r
  exact (psd_entry_le_trace (T-Y) E p r).trans_lt atr

#print axioms source_late_nonEB_from_radius
end
end LeanSuite.PPTSlot
