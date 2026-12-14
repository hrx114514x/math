import Suite.PrattResumeDyadicPrimeLocal

namespace Pratt
open scoped BigOperators
noncomputable section

/-- Integer ranges for Vᵢ≤log m<2Vᵢ with Vᵢ=2^i log 2. -/
def prattMultiplierIndex (i : ℕ) : Finset ℕ :=
  Finset.Ico (2^(2^i : ℕ)) (2^(2^(i+1) : ℕ))

def prattIndexDyads (i : ℕ) : Finset ℕ :=
  Finset.Ico (2^i-1) (2^(i+1))

theorem prattIndexDyads_card (i : ℕ) :
    (prattIndexDyads i).card≤2*2^i := by
  unfold prattIndexDyads
  rw [Nat.card_Ico,pow_succ]
  have H : 0<(2:ℕ)^i := by positivity
  omega

theorem prattMultiplierIndex_dyad (i m : ℕ) (hm : m∈prattMultiplierIndex i) :
    let d := (m-1).log2
    d∈prattIndexDyads i ∧ 2^d<m ∧ m≤2*(2^d) := by
  let d := (m-1).log2
  let j := 2^i
  let k := 2^(i+1)
  have hJ : 0<j := by unfold j; positivity
  have hPow : 1 < (2:ℕ)^j := Nat.one_lt_pow hJ.ne' (by decide : 1<(2:ℕ))
  have Hm := Finset.mem_Ico.mp hm
  change 2^j≤m ∧ m<2^k at Hm
  have hm0 : m-1≠0 := by have H := Hm.1; omega
  have hL : 2^d≤m-1 := Nat.log2_self_le hm0
  have hR : m-1<2^(d+1) := Nat.lt_log2_self
  have hLow : 2^(j-1)≤m-1 := by
    let a := 2^(j-1)
    have ha : 0<a := by unfold a; positivity
    have Ha : 2*a=2^j := by
      rw [mul_comm]
      unfold a
      rw [←pow_succ,show j-1+1=j by omega]
    have H := Hm.1
    rw [←Ha] at H
    omega
  have hDL : j-1≤d := (Nat.le_log2 hm0).mpr hLow
  have hmP : 0<m := by omega
  have hmPred : m-1<m := Nat.sub_lt hmP (by decide)
  have hDU : d<k := by
    apply lt_of_not_ge
    intro hK
    have HH : 2^k≤2^d := pow_le_pow_right' (by decide : 1≤(2:ℕ)) hK
    exact (not_lt_of_ge (HH.trans (hL.trans hmPred.le))) Hm.2
  refine ⟨Finset.mem_Ico.mpr ⟨hDL,hDU⟩,hL.trans_lt hmPred,?_⟩
  change m≤2*2^d
  rw [pow_succ,mul_comm] at hR
  have HmEq : (m-1)+1=m := Nat.sub_add_cancel (by omega)
  rw [←HmEq]
  exact Nat.succ_le_of_lt hR

/-- Dyadic subcover for any weighted selector of the exact natural
    multiplier-index band. No endpoint / tie at a power of two is lost. -/
theorem pratt_index_weight_cover (i : ℕ) (W : ℕ→ℝ) (hW : ∀ m,0≤W m)
    (T : Finset ℕ) (hT : T⊆prattMultiplierIndex i) :
    (∑ m∈T,W m)≤∑ d∈prattIndexDyads i,
      ∑ m∈Finset.Ioc (2^d) (2*2^d),W m := by
  classical
  let f (m : ℕ) := (m-1).log2
  let A (d : ℕ) := T.filter (fun m=> f m=d)
  have HC : (prattIndexDyads i).biUnion A=T := by
    ext m
    simp only [Finset.mem_biUnion,A,Finset.mem_filter]
    constructor
    · rintro ⟨d,_,hm,_⟩
      exact hm
    · intro hm
      exact ⟨f m,(prattMultiplierIndex_dyad i m (hT hm)).1,hm,rfl⟩
  have HD : Set.PairwiseDisjoint (↑(prattIndexDyads i)) A := by
    intro a _ b _ hab
    apply Finset.disjoint_left.mpr
    intro m ha hb
    exact hab ((Finset.mem_filter.mp ha).2.symm.trans (Finset.mem_filter.mp hb).2)
  rw [←HC,Finset.sum_biUnion HD]
  apply Finset.sum_le_sum
  intro d _
  have Hsub : A d⊆Finset.Ioc (2^d) (2*2^d) := by
    intro m hm
    obtain ⟨hmT,he⟩ := Finset.mem_filter.mp hm
    have H := (prattMultiplierIndex_dyad i m (hT hmT)).2
    change 2^(f m)<m ∧ m≤2*2^(f m) at H
    rw [he] at H
    exact Finset.mem_Ioc.mpr H
  exact Finset.sum_le_sum_of_subset_of_nonneg Hsub (fun m _ _=>hW m)

#print axioms prattMultiplierIndex_dyad
#print axioms pratt_index_weight_cover
end
end Pratt
