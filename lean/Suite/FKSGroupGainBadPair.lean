import Suite.FKSGroupGainPairLedger
import Suite.FKSGroupGainUniformLedger

namespace FKS
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2200000
attribute [local instance] Classical.propDecidable
variable {V E : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]

theorem gain_all_bad_dirty (ed : E→Finset V) (h : E→ℝ) (τ σ : ℝ)
    (Bad : Finset E→Prop) (s t : Finset E)
    (hBad : Bad s∨Bad t) (C : highComponentType ed h τ s t)
    (hC : C∈listedMatchingComponents ed (priceHigh h τ s) (priceHigh h τ t)) :
    C∈actualDirtyComponents ed h τ σ Bad s t := by
  unfold actualDirtyComponents
  rw [Finset.mem_filter]
  exact ⟨hC,hBad.imp id Or.inl⟩

theorem gain_bad_pair_upper (ed : E→Finset V) (h : E→ℝ) (τ σ ℓ : ℝ)
    (p : Finset E→ℝ) (bad : Finset (Finset E)) (s t : Finset E)
    (off : highComponentVertex h τ s t→ℝ)
    (n : ℕ) (hn : 1≤n) (hs : s.card≤n) (ht : t.card≤n)
    (hp : ∀ m,0≤p m) (hbad : s∈bad∨t∈bad) (hmin : ∀ e,2≤(ed e).card)
    (rawCost : ℝ) (hCost : rawCost≤4*(n:ℝ)) :
    let a := priceHigh h τ s
    let b := priceHigh h τ t
    let reserve := ∑ C∈listedMatchingComponents ed a b,gainActualComponentReserve ed a b C
    let S := samplingActualPairMarkStats ed h τ σ ℓ (fun m=>m∈bad) s t off
    (rawCost-reserve)+gainSamplingPairMargin S ≤
        gainComponentNuTotal ed (priceHigh h τ Finset.univ) s t+
        gainRowDeletionEnvelope ed h τ σ p s+gainRowDeletionEnvelope ed h τ σ p t+50*(n:ℝ)^2 := by
  classical
  intro a b reserve S
  let I := listedMatchingComponents ed a b
  have hDirty (C : highComponentType ed h τ s t) (hC : C∈I) :
      C∈actualDirtyComponents ed h τ σ (fun m=>m∈bad) s t :=
    gain_all_bad_dirty ed h τ σ (fun m=>m∈bad) s t hbad C hC
  have hR : 0≤reserve := Finset.sum_nonneg fun C _=>by
    rw [gain_actual_component_reserve_image]
    exact gain_component_reserve_nonnegative ed _ _ hmin
  have hDel (m : Finset E) : 0≤gainRowDeletionEnvelope ed h τ σ p m := by
    apply Finset.sum_nonneg
    intro e _
    split
    · unfold marginal
      exact mul_nonneg (by norm_num) (Finset.sum_nonneg (fun f _=>by split <;> simp [hp]))
    · exact le_rfl
  have hsizeA : a.card≤n := (Finset.card_filter_le _ _).trans hs
  have hsizeB : b.card≤n := (Finset.card_filter_le _ _).trans ht
  have hν : -(2*(n:ℝ)) ≤ gainComponentNuTotal ed (priceHigh h τ Finset.univ) s t := by
    have Ha : (a.card:ℝ)≤n := by exact_mod_cast hsizeA
    have Hb : (b.card:ℝ)≤n := by exact_mod_cast hsizeB
    have HL : 0≤gainLinkCount ed (priceHigh h τ Finset.univ) s t := by
      exact Finset.sum_nonneg (fun _ _=>Nat.cast_nonneg _)
    unfold gainComponentNuTotal
    rw [← gain_high_cut_as_inter h τ s,← gain_high_cut_as_inter h τ t]
    change -(2*(n:ℝ)) ≤ 2*gainLinkCount ed (priceHigh h τ Finset.univ) s t-a.card-b.card
    linarith only [Ha,Hb,HL]
  have hP : S.regular=0 ∧ S.single=0 ∧ S.boundary=0 ∧ 0≤S.dirty := by
    unfold S samplingActualPairMarkStats
    dsimp only
    refine ⟨?_,?_,?_,?_⟩
    · apply Finset.sum_eq_zero
      intro C hC
      simp [samplingLedgerP,hDirty C hC]
    · apply Finset.sum_eq_zero
      intro C hC
      simp [samplingLedgerJ,hDirty C hC]
    · apply Finset.sum_eq_zero
      intro C hC
      simp [samplingLedgerD₁,hDirty C hC]
    · apply Finset.sum_nonneg
      intro C hC
      simp [samplingLedgerD₀,hDirty C hC]
  have hPN : S.dirtyLarge≤2*(n:ℝ)^2 := by
    have H₁ : S.dirtyLarge≤∑ C∈I,2*((actualComponentLinks ed a b C).card:ℝ) := by
      apply Finset.sum_le_sum
      intro C hC
      unfold samplingLedgerP₀
      split
      · exact sub_le_self _ (Nat.cast_nonneg _)
      · positivity
    have H₂ := congrArg (fun j : ℕ=>(j:ℝ)) (actualComponent_link_sum ed a b)
    push_cast at H₂
    rw [← Finset.mul_sum,H₂,taggedMatchingLinks_card] at H₁
    have H₃ : (componentLinks ed a b).card≤n*n := by
      calc
        _≤(a.product b).card := Finset.card_filter_le _ _
        _≤_ := (Finset.card_product a b).le.trans (Nat.mul_le_mul hsizeA hsizeB)
    have H₄ : ((componentLinks ed a b).card:ℝ)≤(n:ℝ)*(n:ℝ) := by exact_mod_cast H₃
    nlinarith only [H₁,H₄]
  have HN : (1:ℝ)≤n := by exact_mod_cast hn
  have hSq : (n:ℝ)≤(n:ℝ)^2 := by nlinarith only [HN,mul_nonneg (show 0≤(n:ℝ) by positivity) (sub_nonneg.mpr HN)]
  unfold gainSamplingPairMargin
  rw [hP.1,hP.2.1,hP.2.2.1]
  linarith only [hP.2.2.2,hPN,hCost,hR,hDel s,hDel t,hν,hSq]

#print axioms gain_bad_pair_upper
end
end FKS
