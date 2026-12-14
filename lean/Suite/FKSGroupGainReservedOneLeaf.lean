import Suite.FKSOneLeafOverlap
import Suite.FKSStarSmall
import Suite.FKSGroupGainWeightedReserve

namespace FKS
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 650000
set_option linter.unusedSectionVars false
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]

/-- Complete one-leaf case of the original mixed-clique estimate, given
the actual four disjoint edge groups. No load or arithmetic assumptions
are added to the feasible clique data. -/
theorem gain_mixed_star_one_leaf (edges : E → Finset V) (x : E → ℝ)
    (c l : V) (hcl' : c ≠ l)
    (two left right both : Finset E)
    (hx : Feasible edges x) (hcl : ∀ e f, (edges e ∩ edges f).Nonempty)
    (hpart : two ∪ left ∪ right ∪ both = Finset.univ)
    (h₂ : ∀ e ∈ two, edges e = {c,l})
    (hL : ∀ e ∈ left, 3 ≤ (edges e).card ∧ c ∈ edges e ∧ l ∉ edges e)
    (hR : ∀ e ∈ right, 3 ≤ (edges e).card ∧ c ∉ edges e ∧ l ∈ edges e)
    (hB : ∀ e ∈ both, 3 ≤ (edges e).card ∧ c ∈ edges e ∧ l ∈ edges e) :
    gainReservedCliqueCost edges x ≤ (1-(∑ e, edgeMass edges x e))/3 := by
  let y := edgeMass edges x
  let u := ∑ e ∈ two, y e
  let r := ∑ e ∈ left, y e
  let s := ∑ e ∈ right, y e
  let h := ∑ e ∈ both, y e
  let Y := ∑ e, y e
  let K : ℝ := 25/126
  let G := gainReservedCliqueCost edges x-(1-Y)/3
  have ht (e : E) (he : e ∈ two) :
      (edges e).card = 2 ∧ c ∈ edges e ∧ l ∈ edges e := by
    simp [(h₂ e he),hcl']
  have hd₁ : Disjoint two left := Finset.disjoint_left.mpr (fun e he hf => (hL e hf).2.2 (ht e he).2.2)
  have hd₂ : Disjoint (two ∪ left) right := Finset.disjoint_left.mpr (fun e he hf =>
    (hR e hf).2.1 ((Finset.mem_union.mp he).elim (fun ht' => (ht e ht').2.1) (fun hl' => (hL e hl').2.1)))
  have hd₃ : Disjoint (two ∪ left ∪ right) both := Finset.disjoint_left.mpr (fun e he hf => by
    rcases Finset.mem_union.mp he with he | he
    · rcases Finset.mem_union.mp he with he | he
      · have H := (ht e he).1
        have H' := (hB e hf).1
        omega
      · exact (hL e he).2.2 (hB e hf).2.2
    · exact (hR e he).2.1 (hB e hf).2.1)
  have sum_part (f : E → ℝ) : (∑ e, f e) =
      (∑ e ∈ two, f e)+(∑ e ∈ left, f e)+(∑ e ∈ right, f e)+(∑ e ∈ both, f e) := by
    rw [← hpart,Finset.sum_union hd₃,Finset.sum_union hd₂,Finset.sum_union hd₁]
  have hbig (e : E) (he : e ∉ two) : 3 ≤ (edges e).card := by
    have HH : e ∈ two ∪ left ∪ right ∪ both := by rw [hpart]; exact Finset.mem_univ _
    rcases Finset.mem_union.mp HH with H | H
    · rcases Finset.mem_union.mp H with H | H
      · exact (hL e ((Finset.mem_union.mp H).resolve_left he)).1
      · exact (hR e H).1
    · exact (hB e H).1
  have hmin (e : E) : 1 ≤ (edges e).card := by
    by_cases h₁ : e ∈ two
    · simp [(ht e h₁).1]
    · exact (by decide : 1 ≤ 3).trans (hbig e h₁)
  have hy (e : E) : 0 ≤ y e := mul_nonneg (star_discount_nonneg (hmin e)) (hx.1 e)
  have hY : Y = u+r+s+h := sum_part y
  have hload_mem (Z : Finset E) (z : V) (H : ∀ e ∈ Z, z ∈ edges e) :
      (∑ e ∈ Z, incidence edges z e*y e) = ∑ e ∈ Z, y e :=
    Finset.sum_congr rfl (fun e he => by simp [incidence,H e he])
  have hload_not (Z : Finset E) (z : V) (H : ∀ e ∈ Z, z ∉ edges e) :
      (∑ e ∈ Z, incidence edges z e*y e) = 0 :=
    Finset.sum_eq_zero (fun e he => by simp [incidence,H e he])
  have hc0 : pointMass edges y c = u+h+r := by
    rw [pointMass,sum_part,
      hload_mem two c (fun e he => (ht e he).2.1),
      hload_mem left c (fun e he => (hL e he).2.1),
      hload_not right c (fun e he => (hR e he).2.1),
      hload_mem both c (fun e he => (hB e he).2.1)]
    change u+r+0+h = _
    ring
  have hl0 : pointMass edges y l = u+h+s := by
    rw [pointMass,sum_part,
      hload_mem two l (fun e he => (ht e he).2.2),
      hload_not left l (fun e he => (hL e he).2.2),
      hload_mem right l (fun e he => (hR e he).2.2),
      hload_mem both l (fun e he => (hB e he).2.2)]
    change u+0+s+h = _
    ring
  have hOverlap := one_leaf_overlap edges y c l hcl' left right
    (Finset.disjoint_left.mpr (fun e he hf => (hR e hf).2.1 (hL e he).2.1))
    hy (fun e _ f _ => hcl e f)
    (fun e he => (hL e he).2.2) (fun e he => (hR e he).2.1)
    (u+h) hc0 hl0 (by change Y = _; rw [hY]; change u+r+s+h = u+h+r+s; ring)
  change (u+h)^2+2*r*s ≤ Moments edges y-Y^2 at hOverlap
  have hcap (z : V) (Z : Finset E) (hdis : Disjoint two Z)
      (HT : ∀ e ∈ two, (edges e).card = 2 ∧ z ∈ edges e)
      (HZ : ∀ e ∈ Z, 3 ≤ (edges e).card ∧ z ∈ edges e) :
      0 ≤ u ∧ u ≤ 2/3 ∧ (∑ e ∈ Z, y e) ≤ (9/14)*(2/3-u) := by
    have H := star_center_capacity edges x hx z two Z hdis HT HZ
    exact ⟨H.1,H.2.1,H.2.2.2⟩
  have capL := hcap c (left∪both) (Finset.disjoint_left.mpr (fun e he hf => by
    rcases Finset.mem_union.mp hf with hf | hf
    · exact (Finset.disjoint_left.mp hd₁) he hf
    · exact (Finset.disjoint_left.mp hd₃) (Finset.mem_union_left _ (Finset.mem_union_left _ he)) hf))
    (fun e he => ⟨(ht e he).1,(ht e he).2.1⟩)
    (fun e he => (Finset.mem_union.mp he).elim
      (fun hl' => ⟨(hL e hl').1,(hL e hl').2.1⟩) (fun hb => ⟨(hB e hb).1,(hB e hb).2.1⟩))
  have capR := hcap l (right∪both) (Finset.disjoint_left.mpr (fun e he hf => by
    rcases Finset.mem_union.mp hf with hf | hf
    · exact (Finset.disjoint_left.mp hd₂) (Finset.mem_union_left _ he) hf
    · exact (Finset.disjoint_left.mp hd₃) (Finset.mem_union_left _ (Finset.mem_union_left _ he)) hf))
    (fun e he => ⟨(ht e he).1,(ht e he).2.2⟩)
    (fun e he => (Finset.mem_union.mp he).elim
      (fun hr' => ⟨(hR e hr').1,(hR e hr').2.2⟩) (fun hb => ⟨(hB e hb).1,(hB e hb).2.2⟩))
  rw [Finset.sum_union (Finset.disjoint_left.mpr (fun e he hf => (hL e he).2.2 (hB e hf).2.2))] at capL
  rw [Finset.sum_union (Finset.disjoint_left.mpr (fun e he hf => (hR e he).2.1 (hB e hf).2.1))] at capR
  change 0 ≤ u ∧ u ≤ 2/3 ∧ r+h ≤ (9/14)*(2/3-u) at capL
  change 0 ≤ u ∧ u ≤ 2/3 ∧ s+h ≤ (9/14)*(2/3-u) at capR
  let C (e f : E) := if e ∈ two ∧ f ∉ two then K else 0
  have hcharge (e f : E) : C e f + C f e ≤ rankExcess (edges e).card (edges f).card := by
    have H (e f : E) (he : e ∈ two) (hf : f ∉ two) :
        K ≤ rankExcess (edges e).card (edges f).card := by
      rw [(ht e he).1]
      exact (show K = rankExcess 2 3 by norm_num [K,rankExcess,discount,rankFactor]) ▸
        rankExcess_two_mono (by decide) (hbig f hf)
    by_cases he : e ∈ two <;> by_cases hf : f ∈ two
    · simpa [C,he,hf] using rankExcess_nonneg (hmin e) (hmin f)
    · simpa [C,he,hf] using H e f he hf
    · have hh : rankExcess (edges e).card (edges f).card =
          rankExcess (edges f).card (edges e).card := by unfold rankExcess; ring
      rw [hh]
      simpa [C,he,hf] using H f e hf he
    · simpa [C,he,hf] using rankExcess_nonneg (hmin e) (hmin f)
  have H1 (e f : E) : C e f+C f e ≤ 1 := by
    by_cases he : e∈two <;> by_cases hf : f∈two <;> norm_num [C,he,hf,K]
  have H0 (e f : E) (H : min (edges e).card (edges f).card≠2) : C e f+C f e≤0 := by
    have Hrank (g : E) : 2 ≤ (edges g).card := by
      by_cases hg : g∈two
      · rw [(ht g hg).1]
      · exact (by decide : 2≤3).trans (hbig g hg)
    have HE : e∉two := fun h => H (by rw [(ht e h).1]; exact min_eq_left (Hrank f))
    have HF : f∉two := fun h => H (by rw [min_comm,(ht f h).1]; exact min_eq_left (Hrank e))
    simp [C,HE,HF]
  have hWeighted := gain_weighted_overlap_charges_with_reserve edges x C hx.1 hmin hcl hcharge H1 H0
  have hRem : (∑ e ∈ Finset.univ.filter (fun e => e ∉ two), y e) = r+s+h := by
    have H := Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset E))
      (p := fun e => e ∈ two) (f := y)
    rw [Finset.filter_mem_eq_inter,Finset.univ_inter] at H
    change u+_ = Y at H
    rw [hY] at H
    linarith only [H]
  have hC : (∑ e, ∑ f, C e f*y e*y f) = K*u*(r+s+h) := by
    have he (e : E) : (∑ f, C e f*y e*y f) = if e ∈ two then K*y e*(r+s+h) else 0 := by
      by_cases h : e ∈ two
      · simp only [C,h,true_and,if_true,ite_mul,zero_mul,←Finset.sum_filter,←Finset.mul_sum,hRem]
      · simp [C,h]
    simp_rw [he,←Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter]
    calc
      _ = (∑ e ∈ two, y e)*(K*(r+s+h)) := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro e _
        ring
      _ = _ := by change u*(K*(r+s+h)) = _; ring
  change Moments edges y+(∑ e, ∑ f, C e f*y e*y f)+gainInternalReserve edges x ≤ _ at hWeighted
  rw [hC] at hWeighted
  have hRank (e : E) : ((edges e).card : ℝ)*discount (edges e).card-1 ≤
      if e ∈ two then 1/3 else 2/7 := by
    rw [star_card_surcharge (hmin e)]
    by_cases H : e ∈ two
    · norm_num [H,(ht e H).1,starSurcharge]
    · rw [if_neg H]
      have Hg := star_surcharge_anti (by norm_num : (2:ℝ) ≤ 3)
        (by exact_mod_cast hbig e H : (3:ℝ) ≤ ((edges e).card : ℝ))
      exact Hg.trans (by norm_num [starSurcharge])
  have hRankSum : (∑ e, (((edges e).card : ℝ)*discount (edges e).card-1)*y e) ≤
      u/3+(2/7)*(r+s+h) := by
    apply (Finset.sum_le_sum (fun e _ => mul_le_mul_of_nonneg_right (hRank e) (hy e))).trans_eq
    have H (e : E) : (if e ∈ two then (1:ℝ)/3 else 2/7)*y e =
        (if e ∈ two then (1/3)*y e else 0)+(if e ∉ two then (2/7)*y e else 0) := by
      by_cases h : e ∈ two <;> simp [h]
    simp_rw [H,Finset.sum_add_distrib,←Finset.sum_filter,←Finset.mul_sum,hRem,
      Finset.filter_mem_eq_inter,Finset.univ_inter]
    change (1/3)*u+(2/7)*(r+s+h) = _
    ring
  have hmeet : (∑ e, ∑ f, meetingTerm edges x e f) = Y^2 := by
    simp_rw [meetingTerm,if_pos (hcl _ _),← Finset.mul_sum,← Finset.sum_mul,← pow_two]
    rfl
  have hCost : gainReservedCliqueCost edges x =
      (∑ e, (((edges e).card : ℝ)*discount (edges e).card-1)*y e) +
      (Y^2-(∑ e, ∑ f, overlapTerm edges x e f)+gainInternalReserve edges x) := by
    unfold gainReservedCliqueCost cliqueCost internalCost
    simp only [if_true,Finset.sum_sub_distrib,hmeet]
    ring
  have hGap : Y^2-(∑ e, ∑ f, overlapTerm edges x e f)+gainInternalReserve edges x ≤
      -((u+h)^2+2*r*s)-K*u*(r+s+h) := by
    linarith only [hOverlap,hWeighted]
  have hNum : G ≤ oneLeafValue u r s h := by
    rw [show G = gainReservedCliqueCost edges x-(1-Y)/3 from rfl,hCost]
    apply (sub_le_sub_right (add_le_add hRankSum hGap) _).trans_eq
    rw [hY]
    unfold oneLeafValue K
    ring
  have nonneg (Z : Finset E) : 0 ≤ ∑ e ∈ Z, y e := Finset.sum_nonneg (fun e _ => hy e)
  have H := one_leaf_star_numerical u r s h G capL.1 capL.2.1 (nonneg both) (nonneg left) (nonneg right)
    (by linarith only [capL.2.2]) (by linarith only [capR.2.2]) hNum
  exact sub_nonpos.mp H

#print axioms gain_mixed_star_one_leaf
end
end FKS
