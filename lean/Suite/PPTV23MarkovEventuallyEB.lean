import Suite.PPTV23SeparableInteriorBall
import Suite.PPTV23CyclicMain

namespace LeanSuite.PPTSlot
open Filter
open scoped Matrix BigOperators ComplexOrder Topology
noncomputable section
variable {A : Type} [Fintype A] [DecidableEq A] [Nonempty A]
local notation "M" => Matrix A A ℂ
local notation "L" => M→ₗ[ℂ]M
local notation "C" => Matrix (A×A) (A×A) ℂ
local notation "D" => (depolarizeMap : L)
local notation "J" => PPTChoi.choi

theorem choi_depolarize_limit_eventually_separable {T : Type} (f : T→C) (l : Filter T)
    (hc : Tendsto f l (𝓝 (J D))) (herm : ∀ᶠ t in l,(f t).IsHermitian) :
    ∀ᶠ t in l,productSeparable (f t) := by
  let a : ℝ := (Fintype.card A:ℝ)⁻¹
  have a0 : 0<a := by dsimp [a]; positivity
  have Df : J D=(a:ℂ)•(1:C) := by
    rw [depolarizeMap_choi]
    simp [a]
  have cc : Continuous (fun X : C => entryMass (X-J D)) := by
    simp only [entryMass,Matrix.sub_apply]
    fun_prop
  have mass : Tendsto (fun t => entryMass (f t-J D)) l (𝓝 0) := by
    have z := cc.continuousAt.tendsto.comp hc
    simpa [Function.comp_def,entryMass] using z
  filter_upwards [mass.eventually_lt_const (show 0<a/4 by positivity),herm] with t ht hp
  apply separable_scaled_identity_entryMass_ball (f t) a a0 hp
  rw [← Df]
  exact ht.le

theorem cyclic_finite_EB_time {m : ℕ} {ε : ℝ} (w : CyclicMarkovWitness m ε) :
    ∀ᶠ t : ℝ in atTop,productSeparable (J (w.T t)) := by
  apply choi_depolarize_limit_eventually_separable _ _ w.primitive
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
  exact (w.channel t ht).2.2.isHermitian

#print axioms cyclic_finite_EB_time
end
end LeanSuite.PPTSlot
