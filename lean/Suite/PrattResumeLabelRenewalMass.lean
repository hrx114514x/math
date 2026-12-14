import Suite.PrattResumeLabelRenewalPrimitive
import Suite.PrattResumeLabelRenewalFiniteMeasure

namespace Pratt
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 2100000

def prattLabelMass (u : ℝ) (q : ℕ) : ℝ :=
  prattLabelRenewalProfile (labelCost (prattLabelTest q)) u

def prattLabelExpPrimeCut (u : ℝ) : Finset ℕ :=
  (Finset.Icc 1 ⌊Real.exp u⌋₊).filter Nat.Prime

theorem pratt_label_mass_nonneg (u : ℝ) (q : ℕ) : 0≤prattLabelMass u q := by
  unfold prattLabelMass prattLabelRenewalProfile prattLabelExpPrimeSum
  exact mul_nonneg (Real.exp_pos _).le (Finset.sum_nonneg (fun p _=>pratt_label_indicator_cost_nonneg q p))

theorem pratt_label_mass_support (u : ℝ) (q : ℕ) (hq : q∉prattLabelExpPrimeCut u) :
    prattLabelMass u q=0 := by
  unfold prattLabelMass prattLabelRenewalProfile prattLabelExpPrimeSum
  rw [Finset.sum_eq_zero, mul_zero]
  intro p hp
  obtain ⟨hI,hP⟩ := Finset.mem_filter.mp hp
  apply pratt_label_indicator_cost_vanish q p hP
  by_cases hqP : q.Prime
  · left
    by_contra h
    exact hq (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hqP.pos,
      (le_of_not_gt h).trans (Finset.mem_Icc.mp hI).2⟩,hqP⟩)
  · exact Or.inr hqP

theorem pratt_label_profile_finite_mass (g : ℕ→ℝ) (u : ℝ) :
    prattLabelRenewalProfile (labelCost g) u=
      ∑ q∈prattLabelExpPrimeCut u,g q*prattLabelMass u q := by
  let N := ⌊Real.exp u⌋₊
  let P := prattLabelExpPrimeCut u
  unfold prattLabelRenewalProfile prattLabelExpPrimeSum
  change Real.exp (-u)*(∑ p∈P,labelCost g p) =
    ∑ q∈P,g q*(Real.exp (-u)*(∑ p∈P,labelCost (prattLabelTest q) p))
  have H : (∑ p∈P,labelCost g p)=
      ∑ p∈P,∑ q∈P,g q*labelCost (prattLabelTest q) p := by
    apply Finset.sum_congr rfl
    intro p hp
    obtain ⟨hI,hP⟩ := Finset.mem_filter.mp hp
    exact pratt_label_cost_finite_expansion g N p hP (Finset.mem_Icc.mp hI).2
  rw [H,Finset.sum_comm,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro q hq
  rw [←Finset.mul_sum]
  ring

theorem pratt_label_finite_probe_exact (S : Finset ℕ) (g : ℕ→ℝ) (u : ℝ) :
    prattLabelRenewalProfile (labelCost (fun q=>if q∈S then g q else 0)) u=
      ∑ q∈S,g q*prattLabelMass u q := by
  rw [pratt_label_profile_finite_mass]
  let P := prattLabelExpPrimeCut u
  have HE : (∑ q∈P,(if q∈S then g q else 0)*prattLabelMass u q)=
      ∑ q∈P.filter (fun q=>q∈S),g q*prattLabelMass u q := by
    rw [Finset.sum_filter]
    exact Finset.sum_congr rfl (fun q _=>by by_cases h : q∈S <;> simp [h])
  rw [HE]
  exact Finset.sum_subset (fun q hq=>(Finset.mem_filter.mp hq).2) (fun q hS hN=>by
    have hP : q∉P := fun H=>hN (Finset.mem_filter.mpr ⟨H,hS⟩)
    rw [pratt_label_mass_support u q hP,mul_zero])

#print axioms pratt_label_profile_finite_mass
#print axioms pratt_label_finite_probe_exact
end
end Pratt
