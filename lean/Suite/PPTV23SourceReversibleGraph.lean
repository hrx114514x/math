import Suite.PPTV23ReversibleResetCoefficient

namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators ComplexOrder
noncomputable section

abbrev sourceWalkVertex (n leaves : ℕ) := Fin (n+1) ⊕ (Fin (n+1)×Fin leaves)


def sourcePathAdjacent {n : ℕ} (i j : Fin (n+1)) : Prop :=
    i.val+1=j.val ∨ j.val+1=i.val

instance {n : ℕ} (i j : Fin (n+1)) : Decidable (sourcePathAdjacent i j) :=
  inferInstanceAs (Decidable (_∨_))

def sourceWalkRate {n leaves : ℕ} (delta mu nu : ℝ) : sourceWalkVertex n leaves→sourceWalkVertex n leaves→ℝ
  | .inl i,.inl j => if sourcePathAdjacent i j then delta else 0
  | .inl i,.inr j => if i=j.1 then mu else 0
  | .inr i,.inl j => if i.1=j then mu else 0
  | .inr i,.inr j => if i=j then nu else 0

def sourceWalkIsReset {n leaves : ℕ} : sourceWalkVertex n leaves→sourceWalkVertex n leaves→Bool
  | .inl _,.inl _ => false
  | _,_ => true

theorem sourceWalkRate_symmetric {n leaves : ℕ} (δ μ ν : ℝ) (i j : sourceWalkVertex n leaves) :
    sourceWalkRate δ μ ν i j=sourceWalkRate δ μ ν j i := by
  cases i <;> cases j <;> simp [sourceWalkRate,sourcePathAdjacent,or_comm,eq_comm]

theorem sourceWalkRate_nonneg {n leaves : ℕ} (δ μ ν : ℝ)
    (d : 0≤δ) (m : 0≤μ) (v : 0≤ν) (i j : sourceWalkVertex n leaves) :
    0≤sourceWalkRate δ μ ν i j := by
  cases i <;> cases j <;> simp only [sourceWalkRate] <;> split <;> simp [d,m,v]

variable {A : Type} [Fintype A] [DecidableEq A]
local notation "M" => Matrix A A ℂ
local notation "Local" => M→ₗ[ℂ]M
local notation "D" => (depolarizeMap : Local)
local notation "J" => PPTChoi.choi

def sourceWalkChannel {n leaves : ℕ} (K : ℕ) (F R : Local) : sourceWalkVertex n leaves→sourceWalkVertex n leaves→Local
  | .inl i,.inl j =>
      if i.val+1=j.val ∧ K∣j.val then F
      else if j.val+1=i.val ∧ K∣i.val then R else LinearMap.id
  | _,_ => D

theorem sourceWalkChannel_resets {n leaves : ℕ} (K : ℕ) (F R : Local) (i j : sourceWalkVertex n leaves)
    (h : sourceWalkIsReset i j=true) :
    sourceWalkChannel K F R i j=D := by
  cases i <;> cases j <;> simp_all [sourceWalkChannel,sourceWalkIsReset]

theorem sourceWalkChannel_noreset_self {n leaves : ℕ} (K : ℕ) (F R : Local) (i : sourceWalkVertex n leaves)
    (h : sourceWalkIsReset i i=false) :
    sourceWalkChannel K F R i i=LinearMap.id := by
  cases i with
  | inl i =>
    have z : i.val+1≠i.val := by omega
    simp [sourceWalkChannel,z]
  | inr i => simp [sourceWalkIsReset] at h

theorem sourceWalkChannel_forward {n leaves : ℕ} (K : ℕ) (F R : Local) (i j : Fin (n+1))
    (h : i.val+1=j.val) (k : K∣j.val) :
    sourceWalkChannel K F R (.inl i : sourceWalkVertex n leaves) (.inl j) = F := by simp [sourceWalkChannel,h,k]

theorem sourceWalkChannel_backward {n leaves : ℕ} (K : ℕ) (F R : Local) (i j : Fin (n+1))
    (h : j.val+1=i.val) (k : K∣i.val) :
    sourceWalkChannel K F R (.inl i : sourceWalkVertex n leaves) (.inl j) = R := by
  have z : i.val+1≠j.val := by omega
  simp [sourceWalkChannel,h,k,z]

#print axioms sourceWalkRate_symmetric
#print axioms sourceWalkChannel_forward
end
end LeanSuite.PPTSlot
