import Suite.PPTV24ProbeExactFarMarkov
import Suite.PPTV23MarkovEventuallyEB

namespace LeanSuite.PPTSlot
open Filter
open scoped Matrix ComplexOrder Topology
noncomputable section
variable {A : Type} [Fintype A] [DecidableEq A] [Nonempty A]
local notation "M" => Matrix A A ℂ
local notation "L" => M→ₗ[ℂ]M
local notation "J" => PPTChoi.choi

/-- The first EB time is attained, finite, and strictly after any specified non-EB time. -/
theorem actual_continuous_EB_cut (P : ℝ→L)
    (comp : ∀ s t, P (s+t)=(P s).comp (P t))
    (cp : ∀ t≥0,(J (P t)).PosSemidef)
    (cont : Continuous (fun t => J (P t)))
    (lim : Tendsto (fun t => J (P t)) atTop (𝓝 (J (depolarizeMap : L))))
    (a : ℝ) (a0 : 0≤a) (fail : ¬ productSeparable (J (P a))) :
    ∃ τ : ℝ, a<τ ∧ ∀ t : ℝ, 0≤t → (productSeparable (J (P t)) ↔ τ≤t) := by
  let S := {t : ℝ | 0≤t ∧ productSeparable (J (P t))}
  have hS : IsClosed S :=
    (isClosed_le continuous_const continuous_id).inter (productSeparable_closed.preimage cont)
  have pos : ∀ {s t}, s∈S → s≤t → t∈S := by
    intro s t hs st
    have eq : t=(t-s)+s := by ring
    refine ⟨hs.1.trans st,?_⟩
    rw [eq,comp]
    exact probe_EB_postcompose _ _ (cp _ (sub_nonneg.mpr st)) hs.2
  have ev : ∀ᶠ t : ℝ in atTop, productSeparable (J (P t)) := by
    apply choi_depolarize_limit_eventually_separable _ _ lim
    filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
    exact (cp t ht).isHermitian
  have ne : S.Nonempty := ((eventually_ge_atTop (0:ℝ)).and ev).exists
  have below : BddBelow S := ⟨0,fun _ hx => hx.1⟩
  have sm : sInf S∈S := hS.csInf_mem ne below
  refine ⟨sInf S,lt_of_not_ge (fun h => fail (pos sm h).2),?_⟩
  intro t ht
  exact ⟨fun h => csInf_le below ⟨ht,h⟩,fun h => (pos sm h).2⟩

theorem actual_clock_PPT_EB_times (P : ℝ→L)
    (comp : ∀ s t, P (s+t)=(P s).comp (P t)) (zero : P 0=LinearMap.id)
    (cp : ∀ t≥0,(J (P t)).PosSemidef)
    (cont : Continuous (fun t => J (P t)))
    (lim : Tendsto (fun t => J (P t)) atTop (𝓝 (J (depolarizeMap : L))))
    (ppt : (ptWord (J (P 1))).PosSemidef)
    (m : ℝ) (m0 : 0≤m) (fail : ¬ productSeparable (J (P m))) :
    ∃ tp te : ℝ, 0<tp ∧ tp≤1 ∧ m<te ∧ m<te/tp ∧
      ∀ t : ℝ, 0≤t →
      ((ptWord (J (P t))).PosSemidef ↔ tp≤t) ∧
      (productSeparable (J (P t)) ↔ te≤t) := by
  letI : Nontrivial A := by
    by_cases h : Nontrivial A
    · exact h
    · letI : Subsingleton A := not_nontrivial_iff_subsingleton.mp h
      exact False.elim (fail (probe_subsingleton_separable _ (cp m m0)))
  obtain ⟨i,j,ij⟩ := exists_pair_ne A
  have npt : ¬(ptWord (J (P 0))).PosSemidef := by
    rw [zero,ptWord_choi_identity_swap]
    simpa using bathAntisymmetric_notPSD i j ij 1 0 (by norm_num)
  obtain ⟨tp,tp0,tp1,tpiff⟩ := actual_continuous_PPT_cut P comp cp cont 0 le_rfl ppt npt
  obtain ⟨te,teM,teiff⟩ := actual_continuous_EB_cut P comp cp cont lim m m0 fail
  exact ⟨tp,te,tp0,tp1,teM,(lt_div_iff₀ tp0).2
    ((mul_le_of_le_one_right m0 tp1).trans_lt teM),fun t ht => ⟨tpiff t ht,teiff t ht⟩⟩

#print axioms actual_continuous_EB_cut
#print axioms actual_clock_PPT_EB_times
end
end LeanSuite.PPTSlot
