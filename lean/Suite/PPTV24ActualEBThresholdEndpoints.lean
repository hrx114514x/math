import Suite.PPTV24ActualEBThreshold
import Suite.PPTV24FastResetProperties

namespace LeanSuite.PPTSlot
attribute [local instance] ExactPPTFarMarkov.f ExactPPTFarMarkov.d ExactPPTFarMarkov.nf
open Filter
open scoped Matrix ComplexOrder Topology
noncomputable section
local notation "J" => PPTChoi.choi

theorem CyclicMarkovWitness.actual_PPT_EB_times {m : ℕ} {ε : ℝ} (W : CyclicMarkovWitness m ε) :
    ∃ tp te : ℝ, 0<tp ∧ tp≤1 ∧ (m:ℝ)<te ∧ (m:ℝ)<te/tp ∧
      ∀ t : ℝ, 0≤t →
        ((ptWord (J (W.T t))).PosSemidef ↔ tp≤t) ∧
        (productSeparable (J (W.T t)) ↔ te≤t) :=
  actual_clock_PPT_EB_times W.T W.temporally_comp W.zero
    (fun t h => (W.channel t h).2.2) W.continuous W.primitive W.ppt_at_one.posSemidef
    m (Nat.cast_nonneg _) W.nonEB_at_m

theorem ReversibleMarkovWitness.actual_PPT_EB_times {m : ℕ} (W : ReversibleMarkovWitness m) :
    ∃ tp te : ℝ, 0<tp ∧ tp≤1 ∧ (m:ℝ)<te ∧ (m:ℝ)<te/tp ∧
      ∀ t : ℝ, 0≤t →
        ((ptWord (J (expGenerator W.generator t))).PosSemidef ↔ tp≤t) ∧
        (productSeparable (J (expGenerator W.generator t)) ↔ te≤t) :=
  actual_clock_PPT_EB_times _ W.temporally_comp W.zero
    (fun t h => (W.channel t h).2.2) W.continuous W.primitive W.ppt_at_one.posSemidef
    m (Nat.cast_nonneg _) W.nonEB_at_m

theorem FastResetThreshold.actual_EB_time {m : ℕ} {γ : ℝ} (W : FastResetThreshold m γ)
    (γp : 0<γ) :
    ∃ te : ℝ, (m:ℝ)<te ∧ ∀ t : ℝ, 0≤t →
      ((ptWord (J (W.unitClock t))).PosSemidef ↔ 1≤t) ∧
      (productSeparable (J (W.unitClock t)) ↔ te≤t) := by
  obtain ⟨te,ht,cut⟩ := actual_continuous_EB_cut _ W.unitClock_comp
    (fun t h => (W.unitClock_channel γp.le t h).2.2)
    W.unitClock_cont (W.unitClock_primitive γp) m (Nat.cast_nonneg _) W.late
  exact ⟨te,ht,fun t h => ⟨W.exact_ppt t h,cut t h⟩⟩

theorem ExactPPTFarMarkov.actual_EB_time {m : ℕ} {ε : ℝ} (W : ExactPPTFarMarkov m ε) (e2 : ε≤2) :
    ∃ te : ℝ, (m:ℝ)<te ∧ ∀ t : ℝ, 0≤t →
      ((ptWord (J (W.P t))).PosSemidef ↔ 1≤t) ∧
      (productSeparable (J (W.P t)) ↔ te≤t) := by
  have m0 : (0:ℝ)≤m := Nat.cast_nonneg _
  have late : ¬ productSeparable (J (W.P (m:ℝ))) := by
    intro h
    apply W.all_earlier_far _ m0 le_rfl _ (W.channel _ m0).2.1 h
    rw [sub_self]
    intro A f d X
    letI := f
    letI := d
    have h0 : amplifyChannel (0 : Matrix W.K W.K ℂ →ₗ[ℂ] Matrix W.K W.K ℂ) X=0 := by
      ext i j
      simp [amplifyChannel]
    rw [h0]
    let D : OuterDecomposition (0 : Matrix (A×W.K) (A×W.K) ℂ) :=
      { I := Fin 0, u := fun i => Fin.elim0 i, v := fun i => Fin.elim0 i, eq := by simp }
    exact (nuclearSize_le_cost D).trans (by
      simpa [D,OuterDecomposition.cost] using mul_nonneg (sub_nonneg.mpr e2) (nuclearSize_nonneg X))
  obtain ⟨te,ht,cut⟩ := actual_continuous_EB_cut _ W.comp
    (fun t h => (W.channel t h).2.2) W.continuous W.primitive m m0 late
  exact ⟨te,ht,fun t h => ⟨W.exact_ppt t h,cut t h⟩⟩

#print axioms CyclicMarkovWitness.actual_PPT_EB_times
#print axioms ReversibleMarkovWitness.actual_PPT_EB_times
#print axioms FastResetThreshold.actual_EB_time
#print axioms ExactPPTFarMarkov.actual_EB_time
end
end LeanSuite.PPTSlot
