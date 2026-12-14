import Suite.PrattResumeIteratesAmbientFixedTypical
import Suite.PrattResumeEulerTimeValuation

namespace Pratt
open Set Filter
open scoped Topology Classical
noncomputable section

def prattOriginalPhiProductErrors (primeOnly : Bool) (ε x : ℝ) : Finset ℕ :=
  (prattActualFullPrefix primeOnly ⌊x⌋₊).filter (fun n=>
    ∃ q : ℕ, q.Prime ∧ (q:ℝ)<(Real.log x)^(1-ε) ∧ ¬q∣prattPhiProduct n)

theorem pratt_ambient_good_phi_product (ε x : ℝ) (hx : 1<x) (n q : ℕ) (hn : 0<n)
    (hq : q.Prime) (qBelow : (q:ℝ)<(Real.log x)^(1-ε))
    (H : PrattAmbientFixedGood ε x n) : q∣prattPhiProduct n := by
  let V := Real.log (Real.log x)
  let k := ⌊V⌋₊
  let B := ⌊Real.exp ((1-ε)*V)⌋₊
  change prattLcmUpTo B∣phiAt n k ∧ _ at H
  have QQ : q≤B := by
    rw [Real.rpow_def_of_pos (Real.log_pos hx),mul_comm] at qBelow
    exact (Nat.le_floor_iff (by positivity)).mpr qBelow.le
  have D : q∣prattLcmUpTo B := (pratt_lcm_up_to_dvd_iff _ _).mp (dvd_refl _) q hq.pos QQ
  have dp := D.trans H.1
  have kn : k<n := by
    by_contra! notkn
    rw [pratt_phiAt_one_of_le n hn k notkn] at dp
    exact hq.ne_one (Nat.dvd_one.mp dp)
  unfold prattPhiProduct
  exact dp.trans (Finset.dvd_prod_of_mem (f:=fun t=>phiAt n t) (Finset.mem_range.mpr kn))

/-- The source uniform Phi(n) assertion: the single exceptional set
works simultaneously for every prime q below the original threshold. -/
theorem pratt_iterates_original_phi_product_uniform
    (primeOnly : Bool) (ε : ℝ) (e0 : 0<ε) (e1 : ε≤1)
    (hNear : ∃ U : Set ℝ, IsOpen U ∧ (1:ℝ)∈U ∧
      Tendsto (fun M : ℕ=>((prattFixedTimeStripeErrors primeOnly M ε U).card:ℝ)/
        ((prattLateInputDyad primeOnly M).card:ℝ)) atTop (𝓝 0)) :
    Tendsto (fun x : ℝ=>((prattOriginalPhiProductErrors primeOnly ε x).card:ℝ)/
      ((prattActualFullPrefix primeOnly ⌊x⌋₊).card:ℝ)) atTop (𝓝 0) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (pratt_iterates_original_fixed_time_prefix_typical primeOnly ε e0 e1 hNear)
    (Eventually.of_forall (fun _=>by positivity))
  filter_upwards [eventually_gt_atTop (1:ℝ)] with x hx
  have sub : prattOriginalPhiProductErrors primeOnly ε x⊆prattAmbientFixedErrors primeOnly ε x := by
    intro n h
    obtain ⟨hn,q,hq,qBelow,nd⟩:=Finset.mem_filter.mp h
    apply Finset.mem_filter.mpr
    refine ⟨hn,?_⟩
    intro G
    have hn0 := (show 0<1 by decide : (0:ℕ)<1).trans_le
      (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1
    exact nd (pratt_ambient_good_phi_product ε x hx n q hn0 hq qBelow G)
  exact div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_le_card sub) (by positivity)

#print axioms pratt_ambient_good_phi_product
#print axioms pratt_iterates_original_phi_product_uniform
end
end Pratt
