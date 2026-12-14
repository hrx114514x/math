import Suite.PPTV24UniformizableSource
import Suite.PPTV24DilutedEntangledCorner
import Suite.PPTV24FlagBathCP
import Suite.PPTV24FlagBathReset
import Suite.PPTV24ActualThresholdCut
import Suite.PPTV24ProbeDiamondPostcompose
namespace LeanSuite.PPTSlot
open Filter
open scoped Matrix BigOperators ComplexOrder Topology
noncomputable section
local notation "Mat" => fun A : Type => Matrix A A ℂ
local notation "CJ" => fun A : Type => Matrix (A×A) (A×A) ℂ
local notation "J" => PPTChoi.choi
set_option maxHeartbeats 1500000

structure FastResetThreshold (m : ℕ) (γ : ℝ) where
  K : Type
  [fk : Fintype K]
  [dk : DecidableEq K]
  [nk : Nonempty K]
  V : ℝ→(Mat K→ₗ[ℂ]Mat K)
  τ : ℝ
  time_lo : 1/2<τ
  time_hi : τ≤1
  Vzero : V 0=LinearMap.id
  Vcomp : ∀ s t,V (s+t)=(V s).comp (V t)
  Vbalance : ∀ t,V t 1=1 ∧ ∀ X,(V t X).trace=X.trace
  Vcp : ∀ t≥0,(J (V t)).PosSemidef
  Vsym : ∀ t,HSSelfAdjoint (V t)
  Vcont : Continuous (fun t => J (V t))
  exact_ppt : ∀ t≥0,(ptWord (J (semigroupReset V γ (τ*t)))).PosSemidef ↔ 1≤t
  late : ¬productSeparable (J (semigroupReset V γ (τ*m)))

attribute [instance] FastResetThreshold.fk FastResetThreshold.dk FastResetThreshold.nk

theorem thresholdFlag_choi_continuous {A B : Type}
    [Fintype A] [DecidableEq A] [Nonempty A] [Fintype B] [DecidableEq B] [Nonempty B]
    (G : Mat A→ₗ[ℂ]Mat A) (c δ : ℝ) :
    Continuous (fun t => J (thresholdFlagSemigroup (B:=B) G c δ t)) := by
  have ha := expGenerator_continuous G
  have hb : Continuous (fun t => J (thresholdBathChannel (A:=B) t)) := by
    simp only [thresholdBathChannel,choi_add_linear,choi_smul_linear,thresholdBathDamping]
    fun_prop
  have hc : Continuous (fun t : ℝ => (Real.exp (-(((c+flagBathRate B)/2+δ)*t)):ℂ)) := by fun_prop
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  simp only [thresholdFlagSemigroup,flagBathMap_choi,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
  have x : Continuous (fun t => flagEmbedLeft (B:=B) (J (expGenerator G t)) i j) := by
    rcases i with ⟨p,q⟩
    rcases j with ⟨p',q'⟩
    cases p <;> cases q <;> cases p' <;> cases q' <;> simp only [flagEmbedLeft] <;>
      first | exact continuous_const | exact ((continuous_apply _).comp (continuous_apply _)).comp ha
  have y : Continuous (fun t => flagEmbedRight (A:=A) (J (thresholdBathChannel t)) i j) := by
    rcases i with ⟨p,q⟩
    rcases j with ⟨p',q'⟩
    cases p <;> cases q <;> cases p' <;> cases q' <;> simp only [flagEmbedRight] <;>
      first | exact continuous_const | exact ((continuous_apply _).comp (continuous_apply _)).comp hb
  exact (x.add y).add (hc.mul continuous_const)

theorem finite_fast_reset_exact_threshold (m : ℕ) (hm : 2≤m) (γ : ℝ) (γp : 0<γ) :
    Nonempty (FastResetThreshold m γ) := by
  obtain ⟨W⟩ := finite_uniformizable_source_clock m hm
  let A := W.A
  let G := W.G
  let c := W.rate
  let u (t : ℝ) := Real.exp (-(γ*t))
  have b0 : 0≤(Fintype.card A:ℝ) := Nat.cast_nonneg _
  obtain ⟨L₁,hmix⟩ := strong_reset_diluted_entangled_corner _ W.notEB γ (m:ℝ) γp.le (Nat.cast_nonneg _)
  obtain ⟨L₂,hbath⟩ := thresholdBath_actual_half_NPT γ (Fintype.card A:ℝ) γp.le b0
  let l := max (max L₁ L₂) 2
  let B := Fin l
  have lpos : 0<l := (show 0<2 by decide).trans_le (le_max_right _ _)
  have l₁ : L₁≤l := (le_max_left _ _).trans (le_max_left _ _)
  have l₂ : L₂≤l := (le_max_right _ _).trans (le_max_left _ _)
  letI : Nonempty B := ⟨⟨0,lpos⟩⟩
  let K := A⊕B
  have hcard : Fintype.card K=(Fintype.card A)+l := by simp [K,B,Fintype.card_sum]
  have u01 : u 1<1 := Real.exp_lt_one_iff.mpr (by rw [mul_one]; exact neg_neg_of_pos γp)
  obtain ⟨η,ηp,hpt⟩ := flag_reset_PPT_small_cross
    (expGenerator G 1) (thresholdBathChannel (A:=B) 1) (u 1) (Real.exp_nonneg _) u01
    W.pptOne.posSemidef thresholdBath_PPT_one.posSemidef
  have ev : ∀ᶠ δ : ℝ in atTop, Real.exp (-(((c+flagBathRate B)/2+δ)*1))<η := by
    have t : Tendsto (fun δ : ℝ => ((c+flagBathRate B)/2+δ)*1) atTop atTop := by
      simpa [add_comm] using tendsto_atTop_add_const_right atTop ((c+flagBathRate B)/2) tendsto_id
    exact (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp t)).eventually_lt_const ηp
  obtain ⟨δ,dsmall,d0⟩ := (ev.and (eventually_ge_atTop 0)).exists
  let V := thresholdFlagSemigroup (B:=B) G c δ
  let U := semigroupReset V γ
  have vb (t : ℝ) := thresholdFlagSemigroup_balance (B:=B) G c δ t W.balanced.1 W.balanced.2
  have vc (t : ℝ) (t0 : 0≤t) := thresholdFlagSemigroup_CP (B:=B) G c δ t W.rate_pos d0 t0 W.step_cp
  have vc' (s t : ℝ) := thresholdFlagSemigroup_comp (B:=B) G c δ s t
  have uc (s t : ℝ) : U (s+t)=(U s).comp (U t) :=
    semigroupReset_semigroup V γ vc' (fun t => (vb t).1) (fun t => (vb t).2) s t
  have up (t : ℝ) (ht : 0≤t) : (J (U t)).PosSemidef := by
    unfold U semigroupReset mixDepolarize
    rw [choi_add_linear,choi_smul_linear,choi_smul_linear]
    have e : u t≤1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg γp.le ht))
    exact (LeanSuite.GlueV10.real_smul_psd _ (Real.exp_nonneg _) (vc t ht)).add
      (LeanSuite.GlueV10.real_smul_psd _ (sub_nonneg.mpr e) depolarize_choi_rational_ppt.1)
  have um : ¬productSeparable (J (U (m:ℝ))) := by
    intro e
    have j := flagLeftCorner_sep (B:=B) _ e
    unfold U semigroupReset V thresholdFlagSemigroup at j
    rw [flag_reset_left_exact,hcard,Nat.cast_add] at j
    exact hmix l l₁ (by simpa [neg_mul] using j)
  have up1 : (ptWord (J (U 1))).PosSemidef :=
    (hpt _ (Real.exp_nonneg _) dsmall).posSemidef
  have uph : ¬(ptWord (J (U (1/2)))).PosSemidef := by
    intro p
    have j : (flagRightCorner (A:=A) (ptWord (J (U (1/2))))).PosSemidef := p.submatrix _
    unfold U semigroupReset V thresholdFlagSemigroup at j
    rw [flag_reset_right_exact,hcard,Nat.cast_add] at j
    exact hbath l l₂ B (by simp [B]) (by simpa [thresholdBathResetCorner,neg_mul,B] using j)
  have vcont := thresholdFlag_choi_continuous (B:=B) G c δ
  have ucont : Continuous (fun t => J (U t)) := by
    simp only [U,semigroupReset,mixDepolarize,choi_add_linear,choi_smul_linear,Complex.ofReal_sub,Complex.ofReal_one]
    have ur : Continuous (fun t : ℝ => (Real.exp (-(γ*t)):ℂ)) := by fun_prop
    exact (ur.smul vcont).add ((continuous_const.sub ur).smul continuous_const)
  obtain ⟨τ,τ0,τ1,cut⟩ := actual_continuous_PPT_cut U uc up ucont (1/2) (by norm_num) up1 uph
  have τ0' : 0<τ := by linarith
  have le : τ*(m:ℝ)≤m := mul_le_of_le_one_left (Nat.cast_nonneg _) τ1
  have late : ¬productSeparable (J (U (τ*m))) := by
    intro h
    have q := probe_EB_postcompose (U (m-τ*m)) (U (τ*m)) (up _ (sub_nonneg.mpr le)) h
    rw [←uc,sub_add_cancel] at q
    exact um q
  refine ⟨{K := K
           V := V
           τ := τ
           time_lo := τ0
           time_hi := τ1
           Vzero := thresholdFlagSemigroup_zero G c δ
           Vcomp := vc'
           Vbalance := vb
           Vcp := vc
           Vsym := fun t => thresholdFlagSemigroup_selfadjoint G c δ t W.self
           Vcont := vcont
           exact_ppt := ?_
           late := late}⟩
  intro t ht
  rw [cut _ (mul_nonneg τ0'.le ht)]
  simpa using (mul_le_mul_left τ0' : τ*1≤τ*t ↔ 1≤t)

#print axioms finite_fast_reset_exact_threshold
end
end LeanSuite.PPTSlot
