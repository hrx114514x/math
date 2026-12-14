import Suite.FranklV10Minimal

namespace FranklV10Branches
open Finset Real FranklPivotPrice FranklStrictPerturbation FranklScalarNoLocalMax FranklV10Minimal
open scoped Classical
noncomputable section

theorem objective_scale_down (n : ℕ) (x c : ℕ → ℝ) (v : ℝ)
    (hn : 0 < n) (hx : ∀ j<n, 0 < x j) (hv : 0 < v) :
    objective n (fun j => x j/v) c = objective n x c - log v := by
  have hN : (n:ℝ) ≠ 0 := by positivity
  have hs : (∑ j ∈ range n, log (x j/v)) = (∑ j ∈ range n, log (x j)) - (n:ℝ)*log v := by
    calc
      _ = ∑ j ∈ range n, (log (x j)-log v) := by
        apply sum_congr rfl; intro j hj
        exact log_div (hx _ (mem_range.mp hj)).ne' hv.ne'
      _ = _ := by rw [sum_sub_distrib]; simp [nsmul_eq_mul]
  unfold objective
  rw [hs, sub_div,mul_div_cancel_left₀ _ hN]
  ring

theorem exists_tight {n : ℕ} {x c : ℕ → ℝ}
    (hn : 0 < n) (hopt : MinimalOptimizer n x c) : ∃ j<n, budget x c j=1 := by
  obtain ⟨⟨hx,ho,hc,hb⟩,hm⟩ := hopt
  by_contra! h
  obtain ⟨d,hd,hδ⟩ := uniform_slack (range n) (budget x c)
    (fun j hj => lt_of_le_of_ne (hb _ (mem_range.mp hj)) (h _ (mem_range.mp hj)))
  let v : ℝ := 1-d
  have hv : 0 < v := by
    have hh := hδ 0 (mem_range.mpr hn)
    unfold budget at hh
    simp at hh
    exact (hx 0 hn).trans_le hh
  let y := fun j => x j/v
  have hf : Feasible n y c := by
    refine ⟨(fun j hj => div_pos (hx j hj) hv),
      (fun i j hij => div_le_div_of_nonneg_right (ho hij) hv.le),hc,?_⟩
    intro j hj
    have he : budget y c j = budget x c j/v := by
      unfold budget
      dsimp [y]
      rw [add_div,sum_div]
      simp [mul_div_assoc]
    rw [he]
    exact (div_le_one hv).mpr (hδ _ (mem_range.mpr hj))
  have hlt : objective n x c < objective n y c := by
    rw [objective_scale_down n x c v hn hx hv]
    have hh := log_neg hv (show v<1 by dsimp [v]; linarith)
    linarith
  exact hlt.ne' (hm y c hf hlt.le).1

theorem local_branch_of_not_tie {m k t : ℝ}
    (ht : t < 1) (hne : harmonic k*t ≠ (m-k)/m*(-log (1-t))) :
    ∃ U W ρ : ℝ, 0 < ρ ∧ (W=0 ∨ W=(m-k)/m) ∧
      ∀ z, |z-t|<ρ → charge m k z=localPrice U W z := by
  let L : ℝ → ℝ := fun z => harmonic k*z
  let R : ℝ → ℝ := fun z => (m-k)/m*(-log (1-z))
  have hL : ContinuousAt L t := (continuous_const.mul continuous_id).continuousAt
  have hlog : ContinuousAt (fun z : ℝ => log (1-z)) t :=
    (continuousAt_log (sub_pos.mpr ht).ne').comp (continuous_const.sub continuous_id).continuousAt
  have hR : ContinuousAt R t := continuousAt_const.mul hlog.neg
  have hint : ∀ z, |z-t|<1-t → z ≠ 1 := by
    intro z hz
    rintro rfl
    rw [abs_of_pos (sub_pos.mpr ht)] at hz
    exact (lt_irrefl _ hz)
  rcases lt_or_gt_of_ne hne with h | h
  · have he : ∀ᶠ z in nhds t, L z < R z := hL.eventually_lt hR h
    obtain ⟨d,hd,hD⟩ := Metric.eventually_nhds_iff.mp he
    refine ⟨harmonic k,0,min d (1-t),lt_min hd (sub_pos.mpr ht),Or.inl rfl,?_⟩
    intro z hz
    have hmem : dist z t < d := by rw [Real.dist_eq]; exact hz.trans_le (min_le_left _ _)
    have h1 := hint z (hz.trans_le (min_le_right _ _))
    rw [charge,if_neg h1,min_eq_left (hD hmem).le]
    simp [localPrice,L]
  · have he : ∀ᶠ z in nhds t, R z < L z := hR.eventually_lt hL h
    obtain ⟨d,hd,hD⟩ := Metric.eventually_nhds_iff.mp he
    refine ⟨0,(m-k)/m,min d (1-t),lt_min hd (sub_pos.mpr ht),Or.inr rfl,?_⟩
    intro z hz
    have hmem : dist z t < d := by rw [Real.dist_eq]; exact hz.trans_le (min_le_left _ _)
    have h1 := hint z (hz.trans_le (min_le_right _ _))
    rw [charge,if_neg h1,min_eq_right (hD hmem).le]
    simp [localPrice,L]
    ring

/-- The compact maximizing problem reduces to binary coefficients or
the exact branch tie of the original price, using only smaller dimensions. -/
theorem coefficient_endpoint_or_tie {n i : ℕ} {x c : ℕ → ℝ}
    (hopt : MinimalOptimizer n x c) (hi : i<n-1)
    (ih : ∀ m<n, ∀ y d, Feasible m y d → objective m y d ≤ 0) :
    c i=0 ∨ c i=1 ∨ harmonic ((i:ℝ)+1)*c i = ((n-((i:ℝ)+1))/n)*(-log (1-c i)) := by
  by_contra! hn
  obtain ⟨h0,h1,hnote⟩ := hn
  have ⟨hx,ho,hc,hb⟩ := hopt.1
  have hpos := lt_of_le_of_ne (hc _ hi).1 h0.symm
  have hlt := lt_of_le_of_ne (hc _ hi).2 h1
  have hs (j : ℕ) (hj : j<n) (hj' : j ≤ i) : budget x c j < 1 := by
    apply lt_of_le_of_ne (hb _ hj)
    intro h
    exact h0 (no_positive_coeff_after_tight hopt (show j<n-1 by omega) h
      (ih _ (by omega)) i hj' hi)
  obtain ⟨j,hj,ht⟩ := exists_tight (show 0<n by omega) hopt
  have ht' : i<j := by
    by_contra! h
    exact (hs _ hj h).ne ht
  obtain ⟨U,W,ρ,hρ,hW,hbranch⟩ := local_branch_of_not_tie hlt hnote
  have hW' : 0 ≤ W := by
    rcases hW with rfl | rfl
    · exact le_rfl
    · have hin : ((i:ℝ)+1) ≤ n := by exact_mod_cast (show i+1≤n by omega)
      exact div_nonneg (sub_nonneg.mpr hin) (by positivity)
  obtain ⟨y,d,hy,hyo,hcd,hfb,hobj⟩ :=
    no_local_max n i x c U W ρ hi hx ho hc hpos hlt hb hs ⟨j,hj,ht',ht⟩ hρ hW' hbranch
  exact hobj.ne' (hopt.2 y d ⟨hy,hyo,hcd,hfb⟩ hobj.le).1

end
end FranklV10Branches
#print axioms FranklV10Branches.exists_tight
#print axioms FranklV10Branches.coefficient_endpoint_or_tie
