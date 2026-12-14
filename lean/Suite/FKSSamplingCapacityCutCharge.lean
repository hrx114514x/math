import Suite.FKSSamplingCapacityEndpointScan
import Suite.FKSSamplingCapacityIncidenceCharge
import Suite.FKSSamplingCapacityCircleCharge

namespace FKS
open scoped BigOperators
set_option maxHeartbeats 3500000

namespace CapacityGridSlotInput
variable {m : ℕ} {V : Type} [Fintype V] [DecidableEq V]
variable {ed : Fin m→Finset V} {cap : V→ℕ} (A : CapacityGridSlotInput ed cap)

def capGridLocalStartTapeCharge (n : ℕ) (w : ℕ→ℕ) : ℕ :=
  (capGridCirclePrefixCharged w n).2+
    ∑ j∈Finset.range n,((capGridCirclePrefixCharged w j).2+1)

theorem cap_grid_local_start_tape_charge (n : ℕ) (w : ℕ→ℕ) :
    capGridLocalStartTapeCharge n w≤2*n+n*(2*n+1) := by
  unfold capGridLocalStartTapeCharge
  rw [(cap_grid_circle_prefix_charge w n).2]
  apply Nat.add_le_add_left
  calc
    _ ≤ ∑ _∈Finset.range n,(2*n+1) := by
      apply Finset.sum_le_sum
      intro j hj
      rw [(cap_grid_circle_prefix_charge w j).2]
      have := Finset.mem_range.mp hj
      omega
    _ = _ := by simp [nsmul_eq_mul]

def cutScalarCharge : ℕ :=
    ∑ e : Fin m, ((∑ v∈ed e,capGridLocalStartTapeCharge (cap v) (A.entry e v))+
      ∑ c∈A.cuts e,((capGridNextCharged (A.edge e) (A.cuts e) c).2+2))

/-- Prefix arithmetic, successor tests, width subtraction and grid
division. Finset insertions/deduplication and table membership work
are not treated as rational arithmetic in this ledger. -/
theorem cut_scalar_charge_polynomial (hcap : ∀ v,cap v≤m) :
    A.cutScalarCharge ≤ m*(Fintype.card V*(2*m+m*(2*m+1))+
      (Fintype.card V*m)*(2*(Fintype.card V*m)+2)) := by
  let k := Fintype.card V
  let b := 2*m+m*(2*m+1)
  have hV (e : Fin m) :
      (∑ v∈ed e,capGridLocalStartTapeCharge (cap v) (A.entry e v))≤k*b := by
    calc
      _ ≤ ∑ _∈ed e,b := by
        apply Finset.sum_le_sum
        intro v _
        refine (cap_grid_local_start_tape_charge _ _).trans ?_
        unfold b
        gcongr
        all_goals exact hcap v
      _ = (ed e).card*b := by simp [nsmul_eq_mul]
      _ ≤ _ := Nat.mul_le_mul_right _ (Finset.card_le_univ _)
  have hQ (e : Fin m) : (A.cuts e).card≤k*m := by
    refine (A.cuts_spec e).2.1.trans ?_
    calc
      _ ≤ ∑ _∈ed e,m := Finset.sum_le_sum (fun v _=>hcap v)
      _ = (ed e).card*m := by simp [nsmul_eq_mul]
      _ ≤ _ := Nat.mul_le_mul_right _ (Finset.card_le_univ _)
  have hE (e : Fin m) : (∑ c∈A.cuts e,((capGridNextCharged (A.edge e) (A.cuts e) c).2+2))≤
      (k*m)*(2*(k*m)+2) := by
    calc
      _ ≤ ∑ _∈A.cuts e,(2*(k*m)+2) := by
        apply Finset.sum_le_sum
        intro c _
        exact Nat.add_le_add_right ((cap_grid_next_charged_correct _ _ _).2.trans
          (Nat.mul_le_mul_left _ (hQ e))) _
      _ = (A.cuts e).card*(2*(k*m)+2) := by simp [nsmul_eq_mul]
      _ ≤ _ := Nat.mul_le_mul_right _ (hQ e)
  unfold cutScalarCharge
  calc
    _ ≤ ∑ _ : Fin m,(k*b+(k*m)*(2*(k*m)+2)) :=
      Finset.sum_le_sum (fun e _=>Nat.add_le_add (hV e) (hE e))
    _ = _ := by simp [nsmul_eq_mul,k,b]

#print axioms cut_scalar_charge_polynomial
end CapacityGridSlotInput
end FKS
