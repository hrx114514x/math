import Suite.FKSSamplingExecutableGridBits

namespace FKS
open scoped BigOperators
open LeanSuite.SamplingThinning LeanSuite.SamplingRejection
set_option maxHeartbeats 3150000
set_option linter.unusedSectionVars false
noncomputable section
variable {V E : Type} [DecidableEq V] [Fintype V] [LinearOrder E] [Fintype E]

def samplingFairGridBudget (q : E→ℚ) (V : Type) [Fintype V] (n : ℕ) : ℕ :=
  2*samplingInputDenBits q +
    n*(n+max 1 (Fintype.card V))*(2*n+1) +
    samplingExplicitBitCap n*samplingExplicitFuel n + 2*(n+1)*(n+1)

def samplingOrdinarySizeBudget (E : Type) [Fintype E] (n : ℕ) : ℕ :=
  (Fintype.card E+1)*(1+samplingExplicitFuel n+n+n*n)+Fintype.card E

theorem sampling_ordinary_grid_budget_le (ed : E→Finset V) (q : E→ℚ) (n : ℕ)
    (hE : Fintype.card E≤n) :
    samplingOrdinaryGridBits ed q n≤samplingFairGridBudget q V n := by
  classical
  unfold samplingOrdinaryGridBits samplingFairGridBudget
  let X := {e : E // 2≤(ed e).card}
  let q' (e : X) := q e.val
  let m := Fintype.card X
  let u := max 1 (Fintype.card V)
  have hm : m≤n := (Fintype.card_le_of_injective Subtype.val Subtype.val_injective).trans hE
  have hb : samplingInputDenBits q'≤samplingInputDenBits q := by
    unfold samplingInputDenBits q'
    rw [← Finset.subtype_univ (fun e : E=>2≤(ed e).card),
      Finset.sum_subtype_eq_sum_filter (fun e : E=>((q e).den.log2+1))]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _=>Nat.zero_le _)
  have hd : samplingBasicDetBits V X ≤ n*(n+u) := Nat.mul_le_mul hm (Nat.add_le_add_right hm u)
  have hM : 2*m+1≤2*n+1 := by omega
  have hB := Nat.mul_le_mul hd hM
  change samplingInputDenBits q+samplingInputDenBits q'+samplingBasicDetBits V X*(2*m+1)+
    samplingExplicitBitCap n*samplingExplicitFuel n+2*(n+1)*(n+1)≤_
  change _≤2*samplingInputDenBits q+n*(n+u)*(2*n+1)+
    samplingExplicitBitCap n*samplingExplicitFuel n+2*(n+1)*(n+1)
  omega

/-- Explicit expected number of fair bits for the actual ordinary
output. Its n-dependence is bounded by the proved rational fuel
polynomial and logarithmic line-search cap; all displayed other
factors are elementary polynomial functions of the input size. -/
theorem ordinary_exec_fair_bits_finite_budget (ed : E→Finset V) (q : E→ℚ)
    (n : ℕ) (hn : 2≤n) (verts : List V) (hVerts : ∀ v,v∈verts)
    (hE : Fintype.card E≤n) (hr : ∀ e,1≤(ed e).card ∧ (ed e).card≤n)
    (hq : Feasible ed (fun e=>(q e:ℝ))) :
    ∃ L : List (SamplingAtom E), samplingExecOrdinary ed q n verts=some L ∧
      SamplingListProbability ed L ∧
      (∀ e,listSampleMarginal e L=rationalDiscount (ed e).card*q e) ∧
      let w := L.map Prod.fst
      let A := commonDen w
      ((Nat.clog 2 A:ℕ):ℝ)*(∑' k : ℕ, (1-(A:ℝ)/(roundSize A:ℝ))^k)
        ≤2*(samplingFairGridBudget q V n:ℝ)*(samplingOrdinarySizeBudget E n:ℝ) := by
  obtain ⟨L,D,hRun,hLaw,hLen,hMarg,hD,hDB,hGrid⟩ :=
    sampling_exec_ordinary_correct ed q n hn verts hVerts hE hr hq
  let w := L.map Prod.fst
  have hw (v : ℚ) (hv : v∈w) : denominatorGrid D v := by
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hv
    exact hGrid a ha
  have hLog : Nat.clog 2 D≤samplingFairGridBudget q V n :=
    ((Nat.le_pow_iff_clog_le (by decide : 1<(2:ℕ))).mp
      (hDB.trans (ordinary_grid_numeric_bits ed q n))).trans (sampling_ordinary_grid_budget_le ed q n hE)
  have hLog' : (Nat.clog 2 D:ℝ)≤(samplingFairGridBudget q V n:ℝ) := by exact_mod_cast hLog
  have hLen' : (w.length:ℝ)≤(samplingOrdinarySizeBudget E n:ℝ) := by
    have H : w.length≤samplingOrdinarySizeBudget E n := by
      simpa only [w,List.length_map,samplingOrdinarySizeBudget] using hLen
    exact_mod_cast H
  refine ⟨L,hRun,hLaw,hMarg,?_⟩
  apply (grid_fair_sampler_expected_bits D hD w hw).trans
  exact mul_le_mul (mul_le_mul_of_nonneg_left hLog' (by norm_num)) hLen' (by positivity) (by positivity)

#print axioms ordinary_exec_fair_bits_finite_budget
end
end FKS
