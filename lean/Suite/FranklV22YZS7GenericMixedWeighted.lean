import Suite.FranklV22YZS7GenericMixed
import Suite.FranklV22YZS7AggregateFullEntropy
import Suite.FranklV22YZS7GenSupport
import Suite.FranklV22YZS7LedgerSound
import Suite.FranklV22YZS12GateUpper
namespace FranklV22YZS7GenericMixed
open Real Set Finset FranklV22YZS7Ledger FranklV22YZS7NormalizedCells
open FranklV22YZS7Ray80 (t om)
open FranklV22YZS7BaselineAll FranklV22YZS7MixedTailLedger
open FranklV22YZS7Aggregate FranklV22YZS7GenSupport FranklV22YZS7LedgerSound
open FranklV22YZAdaptiveSecondTier
open FranklV22YZBreakpoints FranklV22ShiftEntropyConcave
open FranklV22YZS12GateOptimizer FranklV22YZS12GateUpper FranklV22YZActualSecondPlane
open scoped BigOperators
theorem actual_generic_mixed_weighted {I C : Type*} [Fintype I] [Fintype C] [DecidableEq C]
    (j : ℕ) (p : PlaneTile)
    (hC : tileCheck p=true) (hL : lowerTile j p=true) (hH : upperTile j p=true)
    (hTL : lowPriceSimple p=true) (hTH : upperPriceCheck p=true)
    (hD : 0≤sqrtU (1-p.left) ∧ 1-p.left≤(sqrtU (1-p.left))^2)
    (hZ : ∀ y ∈ p.weights, y.1≠0 → (officialParams[y.1-1]!:ℝ)∈Icc (0:ℝ) 1)
    (w x : I→ℝ) (tr : I→C)
    (hw : ∀ i,0≤w i) (hW : ∑ i,w i=1) (hx : ∀ i,x i∈Icc (0:ℝ) 1)
    (hm : WAvg w x ∈ Icc (0.61135:ℝ) 1)
    (he : WAvg w (fun i=>h (x i))≤0.295)
    (hCut : aAbove w x 0.993 ∈ Icc (p.left:ℝ) (p.right:ℝ)) :
    (∑ i,w i*score j (x i))≤sqrt (om:ℝ)*sqrt (actualWeightedOptimizer w x tr) := by
  classical
  let U := gBelow w x 0.993
  let V := gAbove w x 0.993
  let a := aAbove w x 0.993
  let P := actualWeightedOptimizer w x tr
  let O := sqrt (om:ℝ)
  have O0 : 0<O := sqrt_pos.2 (by norm_num [om])
  have D : (p.lam:ℝ)*WAvg w (fun i=>h (x i))+(mL p:ℝ)*(WAvg w x-a)+(mH p:ℝ)*a≤0 := by
    have L : mL p=pLo p := by unfold mL pLo pPad; ring
    have H : mH p=pHi p := by
      unfold mH pHi pPad
      split_ifs with E
      · rw [max_eq_left E]
        ring
      · rw [max_eq_right (le_of_not_ge E)]
        ring
    rw [L,H]
    exact (actual_ledger_budget p hC _ _ _ hm he hCut.1 hCut.2).le
  obtain ⟨_,l0,_,_⟩ := of_decide_eq_true hTL
  have E := padded_plane_full_entropy_implies_support w x (fun i=>h (x i)) (fun i=>g (x i))
    (fun i=>score j (x i)/O) (fun i=>0.993≤x i)
    (WAvg w x) a (WAvg w (fun i=>h (x i))) (p.lam:ℝ) (mL p:ℝ) (mH p:ℝ)
    (priceL p:ℝ) (priceH p:ℝ) hw rfl rfl le_rfl (Rat.cast_nonneg.mpr l0)
    (fun i H=>by
      have J := actual_mixed_low_rate j p hL hTL (x i) ⟨(hx i).1,le_of_not_ge H⟩
      exact (div_le_iff₀ O0).2 (by simpa only [mul_comm] using J))
    (fun i H=>by
      have J := actual_mixed_high_rate j p hH hTL hTH (x i) ⟨H,(hx i).2⟩
      exact (div_le_iff₀ O0).2 (by simpa only [mul_comm] using J)) D
  change _≤(priceL p:ℝ)*U+(priceH p:ℝ)*V at E
  have UN : 0≤U := sum_nonneg (fun i _=>by
    apply mul_nonneg (hw i)
    by_cases G : 0.993≤x i <;> simp [G,g])
  have VN : 0≤V := sum_nonneg (fun i _=>by
    apply mul_nonneg (hw i)
    by_cases G : 0.993≤x i <;> simp [G,g])
  have hp : V^2+U^2/(1-a)≤P := original_weighted_gate w x tr hw hW hx 0.993
  have ho : U+V≤sqrt P := by
    apply le_sqrt_of_sq_le
    have G := original_weighted_gate w x tr hw hW hx 0
    simp only [gAbove,gBelow,aAbove,WAvg,fun i=>(hx i).1,if_true,mul_zero,sum_const_zero,
      zero_pow (by decide : (2:ℕ)≠0),zero_div,add_zero] at G
    have Q : U+V=∑ i,w i*g (x i) := by
      unfold U V gBelow gAbove WAvg
      rw [←sum_add_distrib]
      apply sum_congr rfl
      intro i _
      by_cases H : 0.993≤x i <;> simp [H]
    rwa [Q]
  obtain ⟨⟨_,_,pR,_,_⟩,weightGuard,wSum,_,_⟩ := tileCheck_parts p hC
  have A : a<1 := hCut.2.trans_lt (by
    have G : (p.right:ℝ)≤((2/5:ℚ):ℝ) := Rat.cast_le.mpr pR
    norm_num at G
    exact G.trans_lt (by norm_num))
  have V1 : sqrt (1-a)≤(sqrtU (1-p.left):ℝ) := by
    have G := (Rat.cast_le (K:=ℝ)).mpr hD.2
    push_cast at G
    exact sqrt_le_iff.mpr ⟨Rat.cast_nonneg.mpr hD.1,(sub_le_sub_left hCut.1 1).trans G⟩
  have MW : ∀ y∈p.weights,0≤y.2 := by
    intro q hq
    exact (of_decide_eq_true ((List.all_eq_true.mp weightGuard) q hq)).2
  have B := E.trans (tile_perspective_mixture_bound p U V a P UN VN A V1 ho hp MW hZ wSum)
  simp_rw [←mul_div_assoc,←sum_div] at B
  exact by simpa [mul_comm] using (div_le_iff₀ O0).1 B
#print axioms actual_generic_mixed_weighted
end FranklV22YZS7GenericMixed
