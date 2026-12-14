import Suite.FKSSamplingActualFiniteRunCapped
import Suite.FKSSamplingThinningDenominator
import Suite.FKSSamplingUnperturbedClosedStability

namespace FKS
open scoped BigOperators
set_option maxHeartbeats 3300000
set_option linter.unusedSectionVars false
noncomputable section
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]

def samplingInputDen (y : E→ℚ) : ℕ := ∏ e,(y e).den

def samplingInputDenBits (y : E→ℚ) : ℕ := ∑ e,((y e).den.log2+1)

theorem sampling_input_den_bit_bound (y : E→ℚ) :
    0<samplingInputDen y ∧ samplingInputDen y≤2^samplingInputDenBits y := by
  constructor
  · exact Finset.prod_pos (fun e _=>(y e).den_pos)
  · unfold samplingInputDen samplingInputDenBits
    change (∏ e,(y e).den)≤2^(∑ e,((y e).den.log2+1))
    rw [← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_le_prod' fun e _=>
      ((Nat.log2_lt (y e).den_pos.ne').mp (by omega)).le

theorem sampling_input_is_grid (y : E→ℚ) (e : E) :
    LeanSuite.SamplingThinning.denominatorGrid (samplingInputDen y) (y e) := by
  have hB : (y e).den∣samplingInputDen y :=
    Finset.dvd_prod_of_mem (fun i=>(y i).den) (Finset.mem_univ e)
  apply LeanSuite.SamplingThinning.denominatorGrid_multiple hB
  refine ⟨(y e).num,?_⟩
  have hQ : (0:ℚ)<(y e).den := by exact_mod_cast (y e).den_pos
  exact ((div_eq_iff hQ.ne').mp (Rat.num_div_den (y e))).symm

/-- Actual closed ordinary finite sampler. The temporary list is
dyadic and exact final thinning stays on a single denominator grid;
the exponent bound does not count arithmetic used outside this
reduced-instance phase. -/
theorem sampling_actual_reduced_law_with_bits
    (ed : E→Finset V) (x : E→ℝ) (y : E→ℚ) (n N B : ℕ) (hn : 2≤n) (e₀ : E) (v₀ : V)
    (hnE : Fintype.card E≤n) (hY : ∀ i,(y i:ℝ)=edgeMass ed x i)
    (hy : ∀ i,0≤y i ∧ y i≤1) (hRed : HasReducedSamplingGap ed x n)
    (hne : ∀ e,(ed e).Nonempty)
    (hx : x∈(fracSet ed).extremePoints ℝ) (hxp : ∀ e,0<x e)
    (hInj : Function.Injective ed) (hRank : ∀ e,2≤(ed e).card)
    (hExp : (1/2:ℚ)^B≤samplingKappaRat n*samplingGammaRat n/(2*(n:ℚ)))
    (hCut : Real.log (16*(n:ℝ)/(samplingGammaRat n:ℝ)^2)≤
      (N:ℝ)*((samplingKappaRat n:ℝ)^2/(2*(n:ℝ)^2))) :
    ∃ (steps : List (Finset E×ℕ)) (L : List (SamplingAtom E)) (D : ℕ),
      steps.length≤N ∧ (steps.map Prod.snd).sum≤B*steps.length ∧
      L.length≤1+N+Fintype.card E ∧ SamplingListProbability ed L ∧
      (∀ e,samplingLawListMarginal e L=y e) ∧
      0<D ∧ D≤2^(B*N+samplingInputDenBits y) ∧
      (∀ a∈L,LeanSuite.SamplingThinning.denominatorGrid D a.1) := by
  classical
  have hStable (L : List (SamplingAtom E)) (hL : SamplingListProbability ed L)
      (h : E→ℝ) (hh : ∀ e,0≤h e) :
      ActualSamplingStableComparison ed h (actualSamplingListLaw (actualListClip y L)) n := by
    let R := actualListClip y L
    obtain ⟨hV,hMass,hM,_⟩ := actual_list_clip_properties ed L y hL.1 hL.2 (fun e=>(hy e).1)
    have hP := actual_sampling_list_is_law ed R hV hMass
    apply ordinary_sampling_stability_closed ed h x (actualSamplingListLaw R) n v₀
      hP (by omega) hnE hx hxp hInj hRank hx.1 _ hh hne
    intro e
    rw [actual_sampling_list_law_marginal]
    change (listSampleMarginal e (actualListClip y L):ℝ) ≤ _
    rw [hM,Rat.cast_min,hY]
    exact min_le_left _ _
  obtain ⟨steps,L,hN,hS,hDy,hP,hM,hLen,hL⟩ :=
    actual_reduced_rational_sampler_exact_capped ed x y n N hn e₀ hnE hY hy hRed hne hStable B hExp hCut
  let I := (steps.map Prod.snd).sum
  let D := 2^I*samplingInputDen y
  have hD : 0<D := Nat.mul_pos (by positivity) (sampling_input_den_bit_bound y).1
  have hI : I≤B*N := hS.trans (Nat.mul_le_mul_left B hN)
  have hU : D≤2^(B*N+samplingInputDenBits y) := by
    unfold D
    rw [pow_add]
    exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hI) (sampling_input_den_bit_bound y).2
  refine ⟨steps,L,D,hN,hS,hLen,hP,hM,hD,hU,?_⟩
  rw [hL]
  apply LeanSuite.SamplingThinning.denominatorGrid_thinMany
  · intro a ha
    exact LeanSuite.SamplingThinning.denominatorGrid_multiple (Nat.dvd_mul_right _ _)
      (LeanSuite.SamplingThinning.denominatorGrid_dyadic (hDy a ha))
  · intro e _
    exact LeanSuite.SamplingThinning.denominatorGrid_multiple (Nat.dvd_mul_left _ _)
      (sampling_input_is_grid y e)

#print axioms sampling_input_den_bit_bound
#print axioms sampling_actual_reduced_law_with_bits
end
end FKS
