import Suite.RankPointwiseDependence

namespace PPTRank
set_option maxHeartbeats 1500000

private theorem proportional_of_pair_not_independent
    {B K : Type*} [Field K] [AddCommGroup B] [Module K B]
    {x y : B} (hx : x ≠ 0) (h : ¬ LinearIndependent K ![x,y]) :
    ∃ a : K, y = a • x := by
  rw [LinearIndependent.pair_iff' hx] at h
  push_neg at h
  obtain ⟨a,ha⟩ := h
  exact ⟨a,ha.symm⟩

/-- Full elementary dichotomy for the two projected slice operators
in three-by-n.tex. Pointwise dependent values force a single linear
relation among the maps, or a common one-dimensional range. -/
theorem projected_pencil_dichotomy
    {B E : Type*} {K : Type*} [Field K]
    [AddCommGroup B] [Module K B] [AddCommGroup E] [Module K E]
    (S T : B →ₗ[K] E)
    (h : ∀ y, ¬ LinearIndependent K ![S y,T y]) :
    (∃ c : K, T = c • S) ∨ (∃ c : K, S = c • T) ∨
      ∃ v : E, LinearMap.range S ≤ Submodule.span K {v} ∧
        LinearMap.range T ≤ Submodule.span K {v} := by
  classical
  have hs (b : B) (hb : S b ≠ 0) : ∃ c : K, T b = c • S b :=
    proportional_of_pair_not_independent hb (h b)
  have hswap (b : B) : ¬ LinearIndependent K ![T b,S b] := by
    intro hi
    have hs0 : S b ≠ 0 := hi.ne_zero 1
    obtain ⟨c,hc⟩ := hs b hs0
    have hz := hi.eq_zero_of_pair' (s := 1) (t := c) (by simpa using hc)
    exact one_ne_zero hz.1
  have ht (b : B) (hb : T b ≠ 0) : ∃ c : K, S b = c • T b :=
    proportional_of_pair_not_independent hb (hswap b)
  by_cases hS : ∃ u v, LinearIndependent K ![S u,S v]
  · obtain ⟨u,v,huv⟩ := hS
    exact Or.inl (proportional_of_pointwise_proportional S T huv hs)
  by_cases hT : ∃ u v, LinearIndependent K ![T u,T v]
  · obtain ⟨u,v,huv⟩ := hT
    exact Or.inr (Or.inl (proportional_of_pointwise_proportional T S huv ht))
  by_cases hz : S = 0
  · exact Or.inr (Or.inl ⟨0,by simp [hz]⟩)
  by_cases hz' : T = 0
  · exact Or.inl ⟨0,by simp [hz']⟩
  have hw : ∃ w, S w ≠ 0 ∧ T w ≠ 0 := by
    obtain ⟨u,hu⟩ : ∃ u, S u ≠ 0 := by
      apply Classical.byContradiction
      intro hn
      push_neg at hn
      exact hz (LinearMap.ext fun u => hn u)
    obtain ⟨v,hv⟩ : ∃ v, T v ≠ 0 := by
      apply Classical.byContradiction
      intro hn
      push_neg at hn
      exact hz' (LinearMap.ext fun v => hn v)
    by_cases h₁ : T u = 0
    · by_cases h₂ : S v = 0
      · refine ⟨u+v,?_ ,?_⟩
        · simpa [map_add,h₂] using hu
        · simpa [map_add,h₁] using hv
      · exact ⟨v,h₂,hv⟩
    · exact ⟨u,hu,h₁⟩
  obtain ⟨w,hSw,hTw⟩ := hw
  obtain ⟨c,hc⟩ := hs w hSw
  refine Or.inr (Or.inr ⟨S w,?_,?_⟩)
  · rintro _ ⟨y,rfl⟩
    obtain ⟨d,hd⟩ := proportional_of_pair_not_independent hSw (fun h => hS ⟨w,y,h⟩)
    exact Submodule.mem_span_singleton.mpr ⟨d,hd.symm⟩
  · rintro _ ⟨y,rfl⟩
    obtain ⟨d,hd⟩ := proportional_of_pair_not_independent hTw (fun h => hT ⟨w,y,h⟩)
    exact Submodule.mem_span_singleton.mpr ⟨d*c,by rw [mul_smul,←hc,←hd]⟩

#print axioms projected_pencil_dichotomy
end PPTRank
