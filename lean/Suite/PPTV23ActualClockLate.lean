import Suite.PPTV23PTTail
import Suite.PPTV23ClockLateLimit
import Suite.PPTV23ClockDiscard
import Suite.PPTV23ClockSuperMatrix
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

namespace LeanSuite.PPTSlot
open Filter
open scoped Matrix BigOperators ComplexOrder Topology Matrix.L2OpNorm
noncomputable section
variable {A : Type} [Fintype A] [DecidableEq A]
local notation "M" => Matrix A A ℂ
local notation "E" => M→ₗ[ℂ]M
local notation "C" => Matrix (A×A) (A×A) ℂ
local notation "J" => PPTChoi.choi

def clockXi (G : E) (K : ℕ) (hK : 0<K) :=
  assembledBlockLinearMap (fun _ : Fin K => A) (clockMaps G K hK 1)

def clockReadout (G : E) (m : ℕ) (K : ℕ) : C :=
  if hK : 0<K then discardClockCorner K (⟨0,hK⟩:Fin K)
    (J (poissonMap (clockXi G K hK) (((m:ℝ)+1/2)*K))) else 0

theorem clock_readout_HasSum (G : E) (m K : ℕ) (hK : 0<K) :
    HasSum (fun n : ℕ => poissonWeight (((m:ℝ)+1/2)*K) n•J (mapPower0 G (n/K)))
      (clockReadout G m K) := by
  rw [clockReadout,dif_pos hK]
  let D := (discardClockCorner (A:=A) K (⟨0,hK⟩:Fin K)).restrictScalars ℝ
  have hc : Continuous D := LinearMap.continuous_of_finiteDimensional (discardClockCorner K ⟨0,hK⟩)
  have z := (poissonMap_choi_HasSum (clockXi G K hK) (((m:ℝ)+1/2)*K)).map D hc
  convert z using 1
  funext n
  change _=D (poissonWeight _ n•J (mapPower0 (clockXi G K hK) n))
  rw [map_smul]
  congr 1
  exact (clock_all_power_discard G K hK n).symm

theorem clock_readout_tendsto (G : E) (m : ℕ) (p : (J G).PosSemidef)
    (ht : ∀ X,(G X).trace=X.trace) :
    Tendsto (clockReadout G m) atTop (𝓝 (J (mapPower0 G m))) := by
  have tpPow (i : ℕ) : ∀ X,(mapPower0 G i X).trace=X.trace := by
    induction i with
    | zero => simp [mapPower0]
    | succ n ih => simp [mapPower0,LinearMap.comp_apply,ht,ih]
  have b (n : ℕ) (i j : A×A) : ‖J (mapPower0 G n) i j‖≤(Fintype.card A:ℝ) := by
    have q := psd_entry_le_trace _ (mapPower0_choi_psd G p n) i j
    rwa [choi_trace_tp_actual _ (tpPow n),Complex.natCast_re] at q
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_pi_nhds.mpr
  intro j
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _))
  · filter_upwards [eventually_ge_atTop 1] with K hK
    exact clock_wrap_average_entry_error _ _ (Nat.cast_nonneg _) b m K
      (Nat.pos_of_ne_zero (by omega)) _ (clock_readout_HasSum G m K (by omega)) i j
  · have k : Tendsto (fun K : ℕ => ((K:ℝ)⁻¹)) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    let c : ℝ := 2*(Fintype.card A:ℝ)*(4*(m:ℝ)+2)
    have C0 : Tendsto (fun _ : ℕ => c) atTop (𝓝 c) := tendsto_const_nhds
    simpa [div_eq_mul_inv,c] using C0.mul k

#print axioms clock_readout_tendsto
end
end LeanSuite.PPTSlot
