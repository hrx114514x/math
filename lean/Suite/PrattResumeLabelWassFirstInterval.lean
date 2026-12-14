import Suite.PrattResumeLabelFirstReal

namespace Pratt
open scoped BigOperators Classical
noncomputable section

theorem pratt_label_supported_model_cutoff (f : ℕ→ℝ) (N M : ℕ) (hNM : N≤M)
    (hf : ∀ q,N<q→f q=0) :
    prattLabelPrimeChildModel M f=prattLabelPrimeChildModel N f := by
  unfold prattLabelPrimeChildModel
  symm
  apply Finset.sum_subset
  · intro q hq
    obtain ⟨hq,hp⟩:=Finset.mem_filter.mp hq
    obtain ⟨h₁,h₂⟩:=Finset.mem_Icc.mp hq
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨h₁,h₂.trans hNM⟩,hp⟩
  · intro q hq hqN
    obtain ⟨hq,hp⟩:=Finset.mem_filter.mp hq
    apply div_eq_zero_iff.mpr
    left
    apply hf
    by_contra! h
    exact hqN (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hq).1,h⟩,hp⟩)

/-- The truncated signed child-count over a genuine source interval in
the proof of the aggregate transport bound. -/
theorem pratt_labels_wass_first_interval (H : PrattLabelsExternalH) (a : ℝ)
    (ha : 0<a) (ha' : a<1/2) : ∃ K : ℝ,0<K ∧
      ∀ s v : ℝ,4≤s → s≤v → ∀ f : ℕ→ℝ,
        (∀ q,q.Prime→|f q|≤Real.log (q:ℝ)) →
        (∀ q : ℕ,Real.exp s<(q:ℝ)→f q=0) →
        |(prattLabelFirstPrefix ⌊Real.exp v⌋₊ f-prattLabelFirstPrefix ⌊Real.exp s⌋₊ f)-
          (Real.exp v/v-Real.exp s/s)*prattLabelPrimeChildModel ⌊Real.exp s⌋₊ f|≤
            K*(Real.exp v*v^(-a)+Real.exp s*s^(-a)) := by
  obtain ⟨K,hK,HK⟩:=pratt_labels_first_moment_source H a ha ha'
  refine ⟨K,hK,?_⟩
  intro s v hs hsv f hF hSupp
  have hs₀ : 0≤s := by linarith
  have hv₀ : 0≤v := hs₀.trans hsv
  have hN : ⌊Real.exp s⌋₊ ≤ ⌊Real.exp v⌋₊ := Nat.floor_mono (Real.exp_le_exp.mpr hsv)
  have hSupp' (q : ℕ) (hq : ⌊Real.exp s⌋₊<q) : f q=0 :=
    hSupp q (lt_of_not_ge (fun hh=>(not_le_of_gt hq) (Nat.le_floor hh)))
  have hE := pratt_label_supported_model_cutoff f _ _ hN hSupp'
  have Hs := HK (Real.exp s) (Real.one_le_exp hs₀) (by simpa only [Real.log_exp] using hs) f hF
  have Hv := HK (Real.exp v) (Real.one_le_exp hv₀) (by simpa only [Real.log_exp] using hs.trans hsv) f hF
  rw [Real.log_exp] at Hs
  rw [Real.log_exp,hE] at Hv
  let Sv := prattLabelFirstPrefix ⌊Real.exp v⌋₊ f
  let Ss := prattLabelFirstPrefix ⌊Real.exp s⌋₊ f
  let S := prattLabelPrimeChildModel ⌊Real.exp s⌋₊ f
  change |(Sv-Ss)-(Real.exp v/v-Real.exp s/s)*S|≤_
  rw [show (Sv-Ss)-(Real.exp v/v-Real.exp s/s)*S=
    (Sv-Real.exp v/v*S)-(Ss-Real.exp s/s*S) by ring]
  exact (abs_sub _ _).trans ((add_le_add Hv Hs).trans_eq (by ring))

#print axioms pratt_labels_wass_first_interval
end
end Pratt
