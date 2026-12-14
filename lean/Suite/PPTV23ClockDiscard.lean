import Suite.PPTV23ClockChannel
import Suite.PPTV22PaddedCorner

namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators ComplexOrder
noncomputable section
variable {A : Type} [Fintype A] [DecidableEq A]
local notation "M" => Matrix A A ℂ
local notation "J" => PPTChoi.choi

def discardClockCorner (K : ℕ) (i : Fin K) :
    Matrix ((Σ _ : Fin K,A)×(Σ _ : Fin K,A)) ((Σ _ : Fin K,A)×(Σ _ : Fin K,A)) ℂ→ₗ[ℂ]
      Matrix (A×A) (A×A) ℂ where
  toFun X := ∑ j : Fin K, X.submatrix (pairBlockEmbed (fun _ : Fin K => A) i j)
    (pairBlockEmbed (fun _ : Fin K => A) i j)
  map_add' X Y := by rw [← Finset.sum_add_distrib]; rfl
  map_smul' c X := by rw [Finset.smul_sum]; rfl

theorem discardClockCorner_preserves_sep (K : ℕ) (i : Fin K)
    (X : Matrix ((Σ _ : Fin K,A)×(Σ _ : Fin K,A)) ((Σ _ : Fin K,A)×(Σ _ : Fin K,A)) ℂ)
    (h : productSeparable X) : productSeparable (discardClockCorner K i X) :=
  productSeparable_sum_finite Finset.univ _ (fun j _ =>
    any_choi_separable_compression (fun _ : Fin K => A) X h i j)

theorem clock_positive_power_discard (G : M→ₗ[ℂ]M) (K : ℕ) (hK : 0<K) (n : ℕ) (i : Fin K) :
    let Xi := assembledBlockLinearMap (fun _ : Fin K => A) (clockMaps G K hK 1)
    discardClockCorner K i (J (mapPower0 Xi (n+1)))=
      J (mapPower0 G (clockWraps K i (n+1))) := by
  simp only [mapPower0_succ,actual_clock_iterate]
  change (∑ j : Fin K, (J _).submatrix (pairBlockEmbed (fun _ : Fin K => A) i j)
      (pairBlockEmbed (fun _ : Fin K => A) i j))=_
  rw [Finset.sum_eq_single (clockEnd K hK i (n+1))]
  · have e := actual_clock_corner_wraps G K hK (n+1) i
    simpa only [← mapPower0_succ] using e
  · intro j _ hj
    ext p q
    rw [Matrix.submatrix_apply,assembled_choi_inside]
    simp [clockMaps,Ne.symm hj,choi_linear_zero]
  · simp

theorem clock_zero_power_discard (K : ℕ) (i : Fin K) :
    discardClockCorner K i (J (LinearMap.id : Matrix (Σ _ : Fin K,A) (Σ _ : Fin K,A) ℂ→ₗ[ℂ]_))=
      J (LinearMap.id : M→ₗ[ℂ]M) := by
  ext ⟨a,b⟩ ⟨a',b'⟩
  simp only [discardClockCorner,LinearMap.coe_mk,AddHom.coe_mk,Matrix.sum_apply,Matrix.submatrix_apply,
    pairBlockEmbed,PPTChoi.choi,Matrix.of_apply,LinearMap.id_apply,Matrix.stdBasisMatrix]
  rw [Finset.sum_eq_single i]
  · simp [Sigma.mk.inj_iff]
  · intro j _ hj
    simp [Sigma.mk.inj_iff,Ne.symm hj]
  · simp

theorem clock_all_power_discard (G : M→ₗ[ℂ]M) (K : ℕ) (hK : 0<K) (n : ℕ) :
    let Xi := assembledBlockLinearMap (fun _ : Fin K => A) (clockMaps G K hK 1)
    discardClockCorner K ⟨0,hK⟩ (J (mapPower0 Xi n))=J (mapPower0 G (n/K)) := by
  dsimp only
  cases n with
  | zero => simpa [mapPower0] using clock_zero_power_discard (A:=A) K (⟨0,hK⟩:Fin K)
  | succ n =>
    rw [clock_positive_power_discard G K hK n]
    simpa only [start_zero_wraps]

theorem clock_depolarize_discard (K : ℕ) (i : Fin K) (hK : 0<K) :
    discardClockCorner K i (J (depolarizeMap : Matrix (Σ _ : Fin K,A) (Σ _ : Fin K,A) ℂ→ₗ[ℂ]_))=
      J (depolarizeMap : M→ₗ[ℂ]M) := by
  rw [depolarizeMap_choi,depolarizeMap_choi,map_smul]
  have e : discardClockCorner (A:=A) K i 1=(K:ℂ)•(1:Matrix (A×A) (A×A) ℂ) := by
    change (∑ j : Fin K,(1:Matrix _ _ ℂ).submatrix (pairBlockEmbed (fun _ : Fin K => A) i j)
      (pairBlockEmbed (fun _ : Fin K => A) i j))=_
    simp_rw [identity_corner]
    simp [Nat.cast_smul_eq_nsmul]
  rw [e,smul_smul]
  have card : Fintype.card (Σ _ : Fin K,A)=K*Fintype.card A := by simp [Fintype.card_sigma]
  rw [card]
  push_cast
  have kn : (K:ℂ)≠0 := by exact_mod_cast hK.ne'
  rw [mul_inv_rev, mul_assoc,inv_mul_cancel₀ kn,mul_one]

#print axioms clock_all_power_discard
#print axioms clock_depolarize_discard
end
end LeanSuite.PPTSlot
