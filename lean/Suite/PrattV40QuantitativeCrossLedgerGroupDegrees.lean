import Suite.PrattV40QuantitativeCrossClockExplicitSlices
import Suite.PrattV40QuantitativeSurvivingCrossEdgeRealCount
import Suite.PrattV40QuantitativeMultiCrossCharge

namespace QuantitativePratt
open Filter Classical
open scoped BigOperators
noncomputable section

set_option maxHeartbeats 700000 in
/-- All cross exceptions have at most total mass one. The actual
pointwise and degree bounds are charged exactly once per ordered fiber. -/
theorem source_cross_clock_ledger_from_group_degrees :
    ∀ᶠ n : ℝ in atTop, ∀ {α : Type} (R : Finset α) (G : Finset ℕ) (W : Finset ℕ)
      (tag : α → ℕ) (scale : ℕ → ℝ)
      (B : α → α → Prop) (d : (α×ℕ) → (α×ℕ) → ℝ),
      (∀ p ∈ R,tag p ∈ G) →
      (∀ a ∈ G,n ≤ scale a) →
      (G.card:ℝ) ≤ 2*Real.log n → (W.card:ℝ) ≤ 2*Real.log n →
      (∀ p ∈ R,∀ q ∈ R,B p q ↔ B q p) →
      (∀ p ∈ R,∀ q ∈ R,tag p = tag q → ¬B p q) →
      (∀ x y,d x y = d y x) →
      (∀ a ∈ G,((R.filter (fun p => tag p = a)).card:ℝ) ≤ 2*scale a) →
      (∀ a ∈ G,∀ b ∈ G,a < b → ∀ q ∈ R,tag q = b →
        (((R.filter (fun p => tag p = a)).filter (fun p => B p q)).card:ℝ) ≤
          Real.exp ((93/100)*Real.log (scale a))) →
      (∀ p ∈ R,∀ q ∈ R,∀ j ∈ W,∀ l ∈ W,B p q →
        d (p,j) (q,l) ≤ 2*Real.exp ((4/100)*Real.log n)/(scale (tag p)*scale (tag q))) →
      let F := R.product W
      (∑ i ∈ F,∑ j ∈ F,if B i.1 j.1 then d i j else 0) ≤ 1 := by
  filter_upwards [multi_bad_pair_all_times_vanish 32 1 (by norm_num) (by norm_num),
    eventually_ge_atTop (2:ℝ)] with n H hn
  intro α R G W tag scale B d ht hScale hG hW hSym hNo hd hSize hDegree hPoint F
  let S (a : ℕ) := R.filter (fun p => tag p = a)
  let E (a b : ℕ) := ((S a).product (S b)).filter (fun e => B e.1 e.2)
  let C := 4*Real.exp ((-3/100)*Real.log n)
  have hC : 0 ≤ C := by positivity
  have hl (a : ℕ) (ha : a ∈ G) (b : ℕ) (hb : b ∈ G) (hab : a < b)
      (j : ℕ) (hj : j ∈ W) (l : ℕ) (hl : l ∈ W) :
      (∑ e ∈ E a b,d (e.1,j) (e.2,l)) ≤ C := by
    have hD : ((E a b).card:ℝ) ≤ 2*scale b*Real.exp ((93/100)*Real.log (scale a)) := by
      have H := actual_surviving_cross_edge_real_count (S a) (S a) (S b) (Finset.Subset.refl _) B
        (Real.exp ((93/100)*Real.log (scale a))) (fun q hq =>
          hDegree a ha b hb hab q (Finset.mem_filter.mp hq).1 (Finset.mem_filter.mp hq).2)
      exact H.trans (mul_le_mul_of_nonneg_right (hSize b hb) (Real.exp_nonneg _))
    have hPt (e : α×α) (he : e ∈ E a b) :
        d (e.1,j) (e.2,l) ≤ 2*Real.exp ((4/100)*Real.log n)/(scale a*scale b) := by
      obtain ⟨hh,hb⟩ := Finset.mem_filter.mp he
      obtain ⟨h1,h2⟩ := Finset.mem_product.mp hh
      obtain ⟨h1r,h1a⟩ := Finset.mem_filter.mp h1
      obtain ⟨h2r,h2b⟩ := Finset.mem_filter.mp h2
      simpa only [h1a,h2b] using hPoint e.1 h1r e.2 h2r j hj l hl hb
    have H := multi_bad_pair_group_charge (E a b) (fun e => d (e.1,j) (e.2,l)) n (scale a) (scale b) 2
      (by linarith) (hScale a ha) (by linarith [hScale b hb]) (by norm_num) hD hPt
    refine H.trans_eq ?_
    dsimp only [C]
    congr 1
    ring
  have hFiber (a : ℕ) (ha : a ∈ G) (b : ℕ) (hb : b ∈ G)
      (j : ℕ) (hj : j ∈ W) (l : ℕ) (hl' : l ∈ W) :
      (∑ e ∈ E a b,d (e.1,j) (e.2,l)) ≤ C := by
    rcases lt_trichotomy a b with hab | hab | hab
    · exact hl a ha b hb hab j hj l hl'
    · have he : E a b = ∅ := by
        apply Finset.eq_empty_iff_forall_not_mem.mpr
        intro e he
        obtain ⟨hh,he⟩ := Finset.mem_filter.mp he
        obtain ⟨h1,h2⟩ := Finset.mem_product.mp hh
        obtain ⟨h1r,h1a⟩ := Finset.mem_filter.mp h1
        obtain ⟨h2r,h2b⟩ := Finset.mem_filter.mp h2
        exact hNo _ h1r _ h2r (h1a.trans (hab.trans h2b.symm)) he
      simp [he,hC]
    · have he : (E b a).image Prod.swap = E a b := by
        ext e
        rcases e with ⟨p,q⟩
        constructor
        · intro H
          obtain ⟨⟨q',p'⟩,he,h⟩ := Finset.mem_image.mp H
          change (p',q') = (p,q) at h
          obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
          obtain ⟨hF,hB⟩ := Finset.mem_filter.mp he
          obtain ⟨hq,hp⟩ := Finset.mem_product.mp hF
          exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp,hq⟩,
            (hSym _ (Finset.mem_filter.mp hq).1 _ (Finset.mem_filter.mp hp).1).mp hB⟩
        · intro H
          obtain ⟨hF,hB⟩ := Finset.mem_filter.mp H
          obtain ⟨hp,hq⟩ := Finset.mem_product.mp hF
          exact Finset.mem_image.mpr ⟨(q,p),Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
            ⟨hq,hp⟩,(hSym _ (Finset.mem_filter.mp hp).1 _ (Finset.mem_filter.mp hq).1).mp hB⟩,rfl⟩
      rw [← he,Finset.sum_image (fun e _ e' _ h => Prod.swap_injective h)]
      exact (Finset.sum_congr rfl (fun e _ => hd (e.2,j) (e.1,l))).le.trans
        (hl b hb a ha hab l hl' j hj)
  have hSg (a : ℕ) (_ : a ∈ G) (p : α) : p ∈ S a ↔ p ∈ R ∧ tag p = a := by
    simp only [S,Finset.mem_filter]
  have HL := source_cross_clock_slice_ledger R G W tag ht S hSg B d C hC hFiber
  refine HL.trans ?_
  have hV : (0:ℝ) ≤ Real.log n := Real.log_nonneg (by linarith)
  have hc := mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) hG 2)
    (pow_le_pow_left₀ (Nat.cast_nonneg _) hW 2) (by positivity) (by positivity)
  refine (mul_le_mul_of_nonneg_right hc hC).trans ?_
  exact (show (2*Real.log n)^2*(2*Real.log n)^2*C =
    2*32*(Real.log n)^4*Real.exp ((-3/100)*Real.log n) by dsimp [C]; ring).le.trans H

#print axioms source_cross_clock_ledger_from_group_degrees
end
end QuantitativePratt
