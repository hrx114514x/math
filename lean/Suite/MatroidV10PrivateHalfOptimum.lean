import Suite.MatroidV10PrivateHalfIntegral
import Suite.MatroidV10CriticalFace

namespace MatroidBounds
open scoped BigOperators
open Set
noncomputable section
set_option maxHeartbeats 0
variable {E : Type} [Fintype E] [DecidableEq E]

/-- Actual half-integral optimizer for each weighted compatible-pair
    instance in private_slots §5, including prescribed unit coordinates. -/
theorem private_price_half_integral_optimum
    (adj : E → E → Prop) (hNoLoop : ∀ e, ¬adj e e)
    (unit : Finset E) (w u : E → ℝ) (hu : u∈privatePriceFeasible adj unit) :
    ∃ z ∈ privatePriceFeasible adj unit,
      (∀ e, z e=0 ∨ z e=1/2 ∨ z e=1) ∧
      ∀ y∈privatePriceFeasible adj unit,Critical.objective w y≤Critical.objective w z := by
  classical
  let X := privatePriceFeasible adj unit
  let box : Set (E → ℝ) := Set.pi Set.univ (fun _ : E => Set.Icc (0:ℝ) 1)
  let Y : Set (E → ℝ) := ⋂ e : {e : E // e∈unit},{y | y e.val=1}
  let Z : Set (E → ℝ) := ⋂ p : {p : E×E // adj p.1 p.2},{y | y p.val.1+y p.val.2≤1}
  have hEq : X=box∩(Y∩Z) := by
    ext y
    constructor
    · intro hy
      exact ⟨fun e _ => hy.1 e,Set.mem_iInter.mpr (fun e => hy.2.1 e.val e.property),
        Set.mem_iInter.mpr (fun p => hy.2.2 _ _ p.property)⟩
    · rintro ⟨h1,h2,h3⟩
      exact ⟨fun e => h1 e (Set.mem_univ e),fun e he => Set.mem_iInter.mp h2 ⟨e,he⟩,
        fun e f hf => Set.mem_iInter.mp h3 ⟨(e,f),hf⟩⟩
  have hCompact : IsCompact X := by
    rw [hEq]
    exact (isCompact_univ_pi (fun _ => isCompact_Icc)).inter_right
      ((isClosed_iInter fun e => isClosed_eq (continuous_apply e.val) continuous_const).inter
        (isClosed_iInter fun p => isClosed_le ((continuous_apply p.val.1).add (continuous_apply p.val.2))
          continuous_const))
  have hCont : Continuous (Critical.objective w) :=
    continuous_finset_sum _ (fun e _ => continuous_const.mul (continuous_apply e))
  obtain ⟨v,hv,hvM⟩ := hCompact.exists_isMaxOn ⟨u,hu⟩ hCont.continuousOn
  let H := X∩{z | Critical.objective w z=Critical.objective w v}
  have hH : IsCompact H := hCompact.inter_right (isClosed_eq hCont continuous_const)
  obtain ⟨z,hz⟩ := hH.extremePoints_nonempty ⟨v,hv,rfl⟩
  have hzX : z∈X := hz.1.1
  have hVal : Critical.objective w z=Critical.objective w v := hz.1.2
  have hZE : z∈X.extremePoints ℝ := by
    refine ⟨hzX,?_⟩
    intro a ha b hb hab
    have he : Critical.objective w a=Critical.objective w v ∧
        Critical.objective w b=Critical.objective w v := by
      obtain ⟨α,β,hα,hβ,hAB,hZ⟩ := hab
      have hAv := hvM ha
      have hBv := hvM hb
      have hPos : 0<α ∧ 0<β := ⟨hα,hβ⟩
      have hLin : α*Critical.objective w a+β*Critical.objective w b = Critical.objective w v := by
        rw [← hVal,← hZ]
        unfold Critical.objective
        rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro e _
        change α*(w e*a e)+β*(w e*b e)=w e*(α*a e+β*b e)
        ring
      constructor
      · by_contra! hN
        have hL : Critical.objective w a<Critical.objective w v := lt_of_le_of_ne hAv hN
        have hh := add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hL hα)
          (mul_le_mul_of_nonneg_left hBv hβ.le)
        rw [hLin,← add_mul,hAB,one_mul] at hh
        exact lt_irrefl _ hh
      · by_contra! hN
        have hL : Critical.objective w b<Critical.objective w v := lt_of_le_of_ne hBv hN
        have hh := add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left hAv hα.le)
          (mul_lt_mul_of_pos_left hL hβ)
        rw [hLin,← add_mul,hAB,one_mul] at hh
        exact lt_irrefl _ hh
    exact hz.2 ⟨ha,he.1⟩ ⟨hb,he.2⟩ hab
  exact ⟨z,hzX,private_price_extreme_half_integral adj hNoLoop unit z hZE,
    fun y hy => (hvM hy).trans_eq hVal.symm⟩

#print axioms private_price_half_integral_optimum
end
end MatroidBounds
