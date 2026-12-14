import Suite.PrattResumeLabelMertensOmittedMass
import Suite.PrattResumeLabelAllBands
import Suite.PrattResumeLabelUnmarkedDensityPenalty
import Suite.PrattResumeLabelUnmarkedFiniteSieve

namespace Pratt
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 2700000

/-- The full source missing-band density suppression U^{-γ} for every
allowed set T of cardinal less than k. The resulting model-prime product is
still explicit; no extra primality or independence premise is introduced. -/
theorem pratt_label_unmarked_band_product (C θ κ U : ℝ) (d k : ℕ)
    (P T : Finset ℕ) (Aff : ℕ→Prop)
    (hC : 2≤C) (hU : 0<U) (hUκ : 1≤U^κ)
    (hP : ∀ p∈P,p.Prime)
    (hCover : ∀ i∈prattLabelAllBands C θ κ U,prattLabelBand C κ U i⊆P)
    (hT : T∈prattLabelSmallAllowedSets (prattLabelAllBands C θ κ U) k) :
    let S := prattLabelAllBands C θ κ U
    let γ := (θ-κ)*Real.log C/Real.log (8*C)
    let D := Real.exp (4*prattLabelMertensError)*
      Real.exp ((Real.log C)^2/Real.log (8*C))*C^k
    (∏ p∈P,(1-((prattLabelAbsentAndAffineResidues d p
      (prattLabelOmittedExtra C κ U S T p) (Aff p)).card:ℝ)/(p:ℝ)))≤
      (∏ p∈P,(1-(if Aff p ∧ ¬p∣d then (1:ℝ) else 0)/(p:ℝ)))*D*U^(-γ) := by
  classical
  dsimp only
  let S := prattLabelAllBands C θ κ U
  let γ := (θ-κ)*Real.log C/Real.log (8*C)
  let D := Real.exp (4*prattLabelMertensError)*Real.exp ((Real.log C)^2/Real.log (8*C))*C^k
  let A := prattLabelOmittedExtra C κ U S T
  let R := (S\T).biUnion (prattLabelBand C κ U)
  let M := ∏ p∈P,(1-(if Aff p ∧ ¬p∣d then (1:ℝ) else 0)/(p:ℝ))
  have hM : 0≤M := by
    apply Finset.prod_nonneg
    intro p hp
    have h₁ : (2:ℝ)≤p := by exact_mod_cast (hP p hp).two_le
    split
    · exact sub_nonneg.mpr ((div_le_one (by linarith : 0<(p:ℝ))).mpr (by linarith))
    · simp
  have HE : P.filter A=R := by
    ext p
    rw [Finset.mem_filter,Finset.mem_biUnion]
    constructor
    · rintro ⟨hp,⟨i,hi,hT',hpi⟩⟩
      exact ⟨i,Finset.mem_sdiff.mpr ⟨hi,hT'⟩,hpi⟩
    · rintro ⟨i,hi,hpi⟩
      obtain ⟨hiS,hiT⟩:=Finset.mem_sdiff.mp hi
      exact ⟨hCover i hiS hpi,⟨i,hiS,hiT,hpi⟩⟩
  have HH := pratt_label_unmarked_density_penalty P d A Aff hP
  rw [HE] at HH
  have Hmass := pratt_label_mertens_omitted_mass C κ U S T hC hU hUκ
  have hTS : T⊆S := Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1
  have hTk : T.card≤k := (Finset.mem_filter.mp hT).2.le
  have hc : (S\T).card=S.card-T.card := Finset.card_sdiff hTS
  rw [hc,Nat.cast_sub (Finset.card_le_card hTS)] at Hmass
  change ((S.card:ℝ)-(T.card:ℝ))*Real.log C-4*prattLabelMertensError/U^κ≤
    ∑ p∈R,1/(p:ℝ) at Hmass
  have hLog : 0≤Real.log C := Real.log_nonneg (by linarith)
  have hExp :
      Real.exp (-(∑ p∈R,1/(p:ℝ)))≤D*U^(-γ) := by
    have HM : 4*prattLabelMertensError/U^κ≤4*prattLabelMertensError := by
      apply (div_le_iff₀ (by linarith : 0<U^κ)).mpr
      have HH := mul_le_mul_of_nonneg_left hUκ
        (show 0≤4*prattLabelMertensError by exact mul_nonneg (by norm_num) pratt_label_mertens_error_nonneg)
      simpa only [mul_one] using HH
    have hTkR : (T.card:ℝ)≤k := by exact_mod_cast hTk
    have HE1 : -(∑ p∈R,1/(p:ℝ))≤
        -((S.card:ℝ)*Real.log C)+(k:ℝ)*Real.log C+4*prattLabelMertensError := by
      linarith only [Hmass,HM,mul_le_mul_of_nonneg_right hTkR hLog]
    calc
      _ ≤ _ := Real.exp_le_exp.mpr HE1
      _ = Real.exp (-(S.card:ℝ)*Real.log C)*C^k*Real.exp (4*prattLabelMertensError) := by
        rw [Real.exp_add,Real.exp_add,mul_comm (k:ℝ) (Real.log C),
          ←Real.rpow_def_of_pos (by linarith : 0<C),Real.rpow_natCast,neg_mul]
      _ ≤ _ := by
        have H := pratt_label_all_bands_exp_saving C θ κ U hC hU
        exact ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right H (by positivity : 0≤C^k))
          (Real.exp_pos _).le)).trans_eq (by unfold D γ; ring)
  exact HH.trans ((mul_le_mul_of_nonneg_left hExp hM).trans_eq (by ring))

#print axioms pratt_label_unmarked_band_product
end
end Pratt
