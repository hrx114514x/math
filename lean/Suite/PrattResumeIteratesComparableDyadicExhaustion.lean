import Suite.PrattResumeIteratesFixedClockStripe
import Suite.PrattResumeWholePrefixChebyshev

namespace Pratt
open Set Filter
open scoped Topology Classical
noncomputable section

def prattPrefixCut (N : ℕ) : ℕ→ℕ
  | 0=>N
  | j+1=>prattPrefixCut N j/2

theorem pratt_prefix_cut_pow (N j : ℕ) : prattPrefixCut N j=N/2^j := by
  induction j with
  | zero=>simp [prattPrefixCut]
  | succ j ih=>rw [prattPrefixCut,ih,Nat.div_div_eq_div_mul,pow_succ]

theorem pratt_prefix_cut_le (N j : ℕ) : prattPrefixCut N j≤N :=
  (pratt_prefix_cut_pow N j).symm ▸ Nat.div_le_self _ _

theorem pratt_prefix_cut_tendsto (j : ℕ) :
    Tendsto (fun N=>prattPrefixCut N j) atTop atTop := by
  apply tendsto_atTop_atTop.mpr
  intro K
  refine ⟨K*2^j,fun N hn=>?_⟩
  rw [pratt_prefix_cut_pow]
  exact (Nat.le_div_iff_mul_le (by positivity)).mpr hn

theorem pratt_prefix_filtered_partition (primeOnly : Bool) (N : ℕ) (bad : ℕ→Prop)
    [DecidablePred bad] :
    ((prattActualFullPrefix primeOnly N).filter bad).card=
      ((prattActualHalfDyad primeOnly N).filter bad).card+
      ((prattActualFullPrefix primeOnly (N/2)).filter bad).card := by
  let S := prattActualFullPrefix primeOnly N
  let L := prattActualFullPrefix primeOnly (N/2)
  have M : L⊆S := pratt_actual_full_prefix_mono primeOnly (Nat.div_le_self _ _)
  have E : (S \ L).filter bad=S.filter bad \ L.filter bad := by
    ext n
    simp only [Finset.mem_filter,Finset.mem_sdiff]
    tauto
  change (S.filter bad).card=((S \ L).filter bad).card+(L.filter bad).card
  rw [E]
  exact (Finset.card_sdiff_add_card_eq_card (Finset.filter_subset_filter _ M)).symm

/-- At a frozen ambient cutoff, the bad predicate is held fixed
while exactly removing the first j genuine disjoint dyads. -/
theorem pratt_prefix_sum_removed_dyads (primeOnly : Bool) (N j : ℕ)
    (bad : ℕ→Prop) [DecidablePred bad] :
    ((prattActualFullPrefix primeOnly N).filter bad).card=
      (∑ i∈Finset.range j,((prattActualHalfDyad primeOnly (prattPrefixCut N i)).filter bad).card)+
      ((prattActualFullPrefix primeOnly (prattPrefixCut N j)).filter bad).card := by
  induction j with
  | zero=>simp [prattPrefixCut]
  | succ j ih=>
    rw [Finset.sum_range_succ,ih,prattPrefixCut,add_assoc]
    congr 1
    exact pratt_prefix_filtered_partition primeOnly (prattPrefixCut N j) bad

#print axioms pratt_prefix_cut_tendsto
#print axioms pratt_prefix_sum_removed_dyads
end
end Pratt
