import Suite.PrattV14FrequencyCongruence

namespace Pratt
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 650000

/-- The literal divisor-and-primitive-numerator data from a fraction mod 1.
    The zero frequency is represented exactly by (1,0). -/
def ReducedSieveFrequency (s : ℕ) :=
    {x : ℕ×ℕ // x.1∣s ∧ x.2<x.1 ∧ x.2.Coprime x.1}

theorem reducedSieveFrequency_scaled_lt (s : ℕ) (hs : s≠0)
    (x : ReducedSieveFrequency s) : x.val.2*(s/x.val.1)<s := by
  have hmul := Nat.div_mul_cancel x.prop.1
  have hh : 0<s/x.val.1 := by
    apply Nat.pos_of_ne_zero
    intro H
    simp [H] at hmul
    exact hs hmul.symm
  calc
    _ < x.val.1*(s/x.val.1) := Nat.mul_lt_mul_of_pos_right x.prop.2.1 hh
    _ = s := by simpa [Nat.mul_comm] using hmul

theorem reducedSieveFrequency_scaled_gcd (s : ℕ)
    (x : ReducedSieveFrequency s) : (x.val.2*(s/x.val.1)).gcd s=s/x.val.1 := by
  calc
    _ = (x.val.2*(s/x.val.1)).gcd (x.val.1*(s/x.val.1)) := by
      rw [Nat.mul_comm x.val.1,Nat.div_mul_cancel x.prop.1]
    _ = _ := by rw [Nat.gcd_mul_right,x.prop.2.2.gcd_eq_one,one_mul]

def rawToReducedSieveFrequency (s : ℕ) (hs : s≠0) (a : Fin s) : ReducedSieveFrequency s := by
  let g := a.val.gcd s
  have hg : 0<g := Nat.pos_of_ne_zero (Nat.gcd_ne_zero_right hs)
  have hga : g∣a.val := Nat.gcd_dvd_left _ _
  have hgs : g∣s := Nat.gcd_dvd_right _ _
  refine ⟨(s/g,a.val/g), ?_, ?_, Nat.coprime_div_gcd_div_gcd hg⟩
  · exact Nat.div_dvd_of_dvd hgs
  · apply lt_of_not_ge
    intro H
    have HM := Nat.mul_le_mul_right g H
    rw [Nat.div_mul_cancel hgs,Nat.div_mul_cancel hga] at HM
    exact (Nat.not_le_of_gt a.isLt) HM

def reducedToRawSieveFrequency (s : ℕ) (hs : s≠0) (x : ReducedSieveFrequency s) : Fin s :=
    ⟨x.val.2*(s/x.val.1),reducedSieveFrequency_scaled_lt s hs x⟩

def sieveFrequencyReduction (s : ℕ) (hs : s≠0) : Fin s ≃ ReducedSieveFrequency s where
  toFun := rawToReducedSieveFrequency s hs
  invFun := reducedToRawSieveFrequency s hs
  left_inv a := by
    apply Fin.ext
    change a.val / (a.val.gcd s) * (s / (s / (a.val.gcd s))) = a.val
    have hg := Nat.gcd_dvd_right a.val s
    have hpos : 0<s/(a.val.gcd s) :=
      Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hs) hg)
        (Nat.pos_of_ne_zero (Nat.gcd_ne_zero_right hs))
    have hfirst : s/(s/(a.val.gcd s))=a.val.gcd s := by
      calc
        _ = ((s/(a.val.gcd s))*(a.val.gcd s))/(s/(a.val.gcd s)) := by
          rw [Nat.div_mul_cancel hg]
        _ = _ := Nat.mul_div_cancel_left _ hpos
    rw [hfirst]
    exact Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  right_inv x := by
    apply Subtype.ext
    change (s / (x.val.2*(s/x.val.1)).gcd s,
      (x.val.2*(s/x.val.1)) / (x.val.2*(s/x.val.1)).gcd s)=x.val
    rw [reducedSieveFrequency_scaled_gcd s x]
    have hpos : 0<s/x.val.1 :=
      Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hs) x.prop.1)
        (Nat.pos_of_ne_zero (fun hzero => hs (Nat.zero_dvd.mp (hzero ▸ x.prop.1))))
    have hfirst : s/(s/x.val.1)=x.val.1 := by
      calc
        _ = ((s/x.val.1)*x.val.1)/(s/x.val.1) := by rw [Nat.div_mul_cancel x.prop.1]
        _ = _ := Nat.mul_div_cancel_left _ hpos
    rw [hfirst,Nat.mul_div_cancel _ hpos]

#print axioms sieveFrequencyReduction
end
end Pratt
