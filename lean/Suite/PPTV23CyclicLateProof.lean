import Suite.PPTV23ActualClockLate
import Suite.PPTV23ResetChannel

namespace LeanSuite.PPTSlot
open Filter
open scoped Matrix BigOperators Matrix.L2OpNorm ComplexOrder Topology
noncomputable section
variable {A : Type} [Fintype A] [DecidableEq A]
local notation "M" => Matrix A A ℂ
local notation "E" => M→ₗ[ℂ]M
local notation "C" => Matrix (A×A) (A×A) ℂ
local notation "J" => PPTChoi.choi

def sourceClockRate (K m : ℕ) : ℝ := (K:ℝ)*(1+1/(2*(m:ℝ)))

theorem sourceClockRate_mean (K m : ℕ) (hm : 0<m) :
    sourceClockRate K m*m=(((m:ℝ)+1/2)*K) := by
  have z : (m:ℝ)≠0 := by exact_mod_cast hm.ne'
  dsimp [sourceClockRate]
  field_simp
  ring

theorem actual_cyclic_time_readout_eventually_nonsep (G : E) (m : ℕ) (hm : 0<m) (gamma : ℝ)
    (p : (J G).PosSemidef) (ht : ∀ X,(G X).trace=X.trace)
    (hn : ¬productSeparable (Real.exp (-(gamma*m))•J (mapPower0 G m)+
      (1-Real.exp (-(gamma*m)))•J (depolarizeMap:E))) :
    ∀ᶠ K : ℕ in atTop, ∀ hK : 0<K,
    ¬productSeparable (J (resetMap (clockXi G K hK) depolarizeMap
      (sourceClockRate K m) gamma m)) := by
  let u := Real.exp (-(gamma*m))
  let V (K : ℕ) := u•clockReadout G m K+(1-u)•J (depolarizeMap:E)
  have lt : Tendsto V atTop (𝓝 (u•J (mapPower0 G m)+(1-u)•J (depolarizeMap:E))) :=
    (tendsto_const_nhds.smul (clock_readout_tendsto G m p ht)).add tendsto_const_nhds
  have U : ∀ᶠ K in atTop, ¬productSeparable (V K) := by
    change V ⁻¹' ({X:C | productSeparable X}ᶜ) ∈ atTop
    exact lt (productSeparable_closed.isOpen_compl.mem_nhds hn)
  filter_upwards [U] with K nk
  intro hK sep
  have c := discardClockCorner_preserves_sep K (⟨0,hK⟩:Fin K) _ sep
  apply nk
  have e := resetMap_decomposition (clockXi G K hK) depolarizeMap (sourceClockRate K m) gamma (m:ℝ)
  rw [sourceClockRate_mean K m hm] at e
  rw [e] at c
  change productSeparable (discardClockCorner K ⟨0,hK⟩ (J ((u:ℂ)•poissonMap (clockXi G K hK)
    (((m:ℝ)+1/2)*K)+((1-u:ℝ):ℂ)•depolarizeMap))) at c
  rw [choi_add_linear,choi_smul_linear,choi_smul_linear,map_add,map_smul,map_smul,clock_depolarize_discard K _ hK] at c
  simpa only [V,clockReadout,dif_pos hK] using c

#print axioms actual_cyclic_time_readout_eventually_nonsep
end
end LeanSuite.PPTSlot
