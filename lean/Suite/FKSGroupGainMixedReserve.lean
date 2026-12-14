import Suite.FKSGroupGainInternalReserve

namespace FKS
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
variable {V E : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]

theorem gain_mixed_star_reserved_cost (edges : E → Finset V) (x : E → ℝ) (c : V)
    (two large avoid : Finset E) (leaf : E → V)
    (hx : Feasible edges x) (hcl : ∀ e f, (edges e ∩ edges f).Nonempty)
    (hpart : two ∪ large ∪ avoid = Finset.univ)
    (h₂ : ∀ e ∈ two, (edges e).card = 2 ∧ ({c, leaf e} : Finset V) = edges e)
    (h₃ : ∀ e ∈ large, 3 ≤ (edges e).card ∧ c ∈ edges e)
    (ha : ∀ e ∈ avoid, 3 ≤ (edges e).card ∧ c ∉ edges e)
    (hinj : Set.InjOn leaf (two : Set E)) :
    let y := edgeMass edges x
    let u := ∑ e ∈ two, y e
    let v := ∑ e ∈ large, y e
    let w := ∑ e ∈ avoid, y e
    let A := ∑ a, (starLoad edges y c (two ∪ large) a)^2
    let B := ∑ a, (starLoad edges y c avoid a)^2
    let j := max 3 two.card
    gainReservedCliqueCost edges x-(1-(∑ e, y e))/3 ≤
      2*u/3+(13/21-(25/126)*u)*v+(1/3+starSurcharge j-rankCredit j*u)*w-1/3-A-B+w^2 := by
  dsimp only
  let y := edgeMass edges x
  let u := ∑ e ∈ two, y e
  let v := ∑ e ∈ large, y e
  let w := ∑ e ∈ avoid, y e
  let A := ∑ a, (starLoad edges y c (two ∪ large) a)^2
  let B := ∑ a, (starLoad edges y c avoid a)^2
  let j := max 3 two.card
  have hc (e : E) (he : e ∈ two) : c ∈ edges e := by rw [← (h₂ e he).2]; simp
  have hs (e : E) (he : e ∈ two ∪ large) : c ∈ edges e := by
    rcases Finset.mem_union.mp he with he | he
    · exact hc e he
    · exact (h₃ e he).2
  have hdis₁ : Disjoint two large := Finset.disjoint_left.mpr (fun e h h' => by
    have h0 := (h₂ e h).1
    have h1 := (h₃ e h').1
    omega)
  have hdis₂ : Disjoint (two ∪ large) avoid :=
    Finset.disjoint_left.mpr (fun e he hf => (ha e hf).2 (hs e he))
  have cover (e : E) (he : e ∈ avoid) (f : E) (hf : f ∈ two) : leaf f ∈ edges e := by
    obtain ⟨a,ha'⟩ := hcl e f
    obtain ⟨h1,h2⟩ := Finset.mem_inter.mp ha'
    rw [← (h₂ f hf).2] at h2
    have ht : a = c ∨ a = leaf f := by simpa using h2
    rcases ht with (rfl | rfl)
    · exact ((ha e he).2 h1).elim
    · exact h1
  have hj (e : E) (he : e ∈ avoid) : j ≤ (edges e).card := by
    apply max_le (ha e he).1
    have h : two.image leaf ⊆ edges e := by
      intro a ha'
      obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp ha'
      exact cover e he f hf
    simpa only [Finset.card_image_of_injOn hinj] using Finset.card_le_card h
  have hall (e : E) : e ∈ two ∪ large ∪ avoid := by rw [hpart]; exact Finset.mem_univ _
  have hmin (e : E) : 1 ≤ (edges e).card := by
    rcases Finset.mem_union.mp (hall e) with he | he
    · rcases Finset.mem_union.mp he with he | he
      · simpa [(h₂ e he).1]
      · exact (by decide : 1 ≤ 3).trans (h₃ e he).1
    · exact (by decide : 1 ≤ 3).trans (ha e he).1
  have hy (e : E) : 0 ≤ y e :=
    mul_nonneg (star_discount_nonneg (hmin e)) (hx.1 e)
  have hm : (∑ e, y e) = u+v+w := by
    rw [← hpart,Finset.sum_union hdis₂,Finset.sum_union hdis₁]
  have hsol := star_overlap_loss edges y c (two ∪ large) avoid hy hdis₂ hpart hs (fun e he => (ha e he).2) hcl
  change A+B-w^2 ≤ Moments edges y-(∑ e, y e)^2 at hsol
  let K : ℝ := 25/126
  let L : ℝ := rankCredit j
  let F (f : E) : ℝ := if f ∈ large then K else if f ∈ avoid then L else 0
  let C (e f : E) : ℝ := if e ∈ two then F f else 0
  have hf₂ (e : E) (he : e ∈ two) : F e = 0 := by
    have n3 : e ∉ large := fun h => (Finset.disjoint_left.mp hdis₁) he h
    have na : e ∉ avoid := fun h => (Finset.disjoint_left.mp hdis₂) (Finset.mem_union_left _ he) h
    simp [F,n3,na]
  have hf (e f : E) (he : e ∈ two) : F f ≤ rankExcess (edges e).card (edges f).card := by
    rw [(h₂ e he).1]
    by_cases h : f ∈ large
    · simp only [F,h,if_true,K]
      have hh := rankExcess_two_mono (by decide : 2 ≤ 3) (h₃ f h).1
      norm_num [rankExcess,discount,rankFactor] at hh ⊢
      exact hh
    · by_cases h' : f ∈ avoid
      · simp only [F,h,h',if_false,if_true,L,rankCredit]
        exact (min_le_right _ _).trans (rankExcess_two_mono
          ((by decide : 2 ≤ 3).trans (le_max_left _ _)) (hj f h'))
      · simp only [F,h,h',if_false]
        exact rankExcess_nonneg (by decide) (hmin f)
  have hC (e f : E) : C e f + C f e ≤ rankExcess (edges e).card (edges f).card := by
    by_cases he : e ∈ two <;> by_cases hf' : f ∈ two
    · simpa [C,he,hf',hf₂ e he,hf₂ f hf'] using rankExcess_nonneg (hmin e) (hmin f)
    · simpa [C,he,hf'] using hf e f he
    · have hsym : rankExcess (edges e).card (edges f).card =
          rankExcess (edges f).card (edges e).card := by unfold rankExcess; ring
      rw [hsym]
      simpa [C,he,hf'] using hf f e hf'
    · simpa [C,he,hf'] using rankExcess_nonneg (hmin e) (hmin f)
  have hExtra (e f : E) :
      C e f+C f e+gainStaticRankReserve (edges e).card (edges f).card≤
        rankExcess (edges e).card (edges f).card := by
    unfold gainStaticRankReserve
    split
    · rename_i hh
      have HB : C e f+C f e≤1 := by
        have hF (g : E) : F g≤1 := by
          unfold F
          split
          · norm_num [K]
          · split
            · exact min_le_left _ _
            · norm_num
        by_cases he : e∈two <;> by_cases hf' : f∈two
        · simp [C,he,hf',hf₂ e he,hf₂ f hf']
        · simpa [C,he,hf'] using hF f
        · simpa [C,he,hf'] using hF e
        · simp [C,he,hf']
      by_cases hRank : rankExcess (edges e).card (edges f).card≤1
      · rw [max_eq_right (sub_nonpos.mpr hRank),add_zero]
        exact hC e f
      · rw [max_eq_left (sub_nonneg.mpr (le_of_not_ge hRank))]
        linarith only [HB]
    · rename_i hh
      have Hr (g : E) : 2 ≤ (edges g).card := by
        rcases Finset.mem_union.mp (hall g) with hg | hg
        · rcases Finset.mem_union.mp hg with hg | hg
          · rw [(h₂ g hg).1]
          · exact (by decide : 2 ≤ 3).trans (h₃ g hg).1
        · exact (by decide : 2 ≤ 3).trans (ha g hg).1
      have he : e∉two := fun H => hh (by rw [(h₂ e H).1]; exact min_eq_left (Hr f))
      have hf' : f∉two := fun H => hh (by rw [min_comm,(h₂ f H).1]; exact min_eq_left (Hr e))
      simp [C,he,hf']
  let C' (e f : E) := C e f+gainStaticRankReserve (edges e).card (edges f).card/2
  have hC' (e f : E) : C' e f+C' f e≤rankExcess (edges e).card (edges f).card := by
    unfold C'
    rw [gainStaticRankReserve_symm (edges e).card (edges f).card]
    linarith only [hExtra e f]
  have hweighted := weighted_overlap_charges edges x C' hx.1 hmin hcl hC'
  have HX : (∑ e,∑ f,C' e f*y e*y f) =
      (∑ e,∑ f,C e f*y e*y f)+gainInternalReserve edges x := by
    unfold gainInternalReserve
    simp only [C',add_mul,Finset.sum_add_distrib,y]
  change Moments edges y+(∑ e,∑ f,C' e f*y e*y f)≤_ at hweighted
  rw [HX] at hweighted
  have hFC : (∑ f, F f*y f) = K*v+L*w := by
    have hc' (f : E) : F f*y f =
        (if f ∈ large then K*y f else 0)+(if f ∈ avoid then L*y f else 0) := by
      by_cases h : f ∈ large
      · have hn : f ∉ avoid := fun ha' => (Finset.disjoint_left.mp hdis₂) (Finset.mem_union_right _ h) ha'
        simp [F,h,hn]
      · by_cases h' : f ∈ avoid <;> simp [F,h,h']
    simp_rw [hc',Finset.sum_add_distrib,← Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter,← Finset.mul_sum]
    rfl
  have hsumC : (∑ e, ∑ f, C e f*y e*y f) = K*u*v+L*u*w := by
    have hrow (e : E) : (∑ f, C e f*y e*y f) = if e ∈ two then y e*(K*v+L*w) else 0 := by
      by_cases he : e ∈ two
      · rw [if_pos he,← hFC,Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro f _
        simp only [C,he,if_true]
        ring
      · simp [C,he]
    simp_rw [hrow]
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter,Finset.univ_inter, ← Finset.sum_mul]
    change u*(K*v+L*w) = _
    ring
  rw [hsumC] at hweighted
  have hrank (e : E) : ((edges e).card : ℝ)*discount (edges e).card-1 =
      starSurcharge (edges e).card := star_card_surcharge (hmin e)
  have h2 : (∑ e ∈ two, starSurcharge (edges e).card*y e) = u/3 := by
    rw [show u/3 = (1/3)*u by ring,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro e he
    norm_num [starSurcharge,(h₂ e he).1,div_eq_mul_inv,mul_comm]
  have h3 : (∑ e ∈ large, starSurcharge (edges e).card*y e) ≤ (2/7)*v := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro e he
    have H := star_surcharge_anti (by norm_num : (2:ℝ) ≤ 3)
      (by exact_mod_cast (h₃ e he).1 : (3:ℝ) ≤ ((edges e).card : ℝ))
    exact mul_le_mul_of_nonneg_right (H.trans (by norm_num [starSurcharge])) (hy e)
  have h4 : (∑ e ∈ avoid, starSurcharge (edges e).card*y e) ≤ starSurcharge j*w := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro e he
    have hh : 2 ≤ j := (by decide : 2 ≤ 3).trans (le_max_left _ _)
    exact mul_le_mul_of_nonneg_right (star_surcharge_anti
      (by exact_mod_cast hh) (by exact_mod_cast hj e he)) (hy e)
  have hsumA : (∑ e, (((edges e).card : ℝ)*discount (edges e).card-1)*y e)
      ≤ u/3+(2/7)*v+starSurcharge j*w := by
    simp_rw [hrank]
    rw [← hpart,Finset.sum_union hdis₂,Finset.sum_union hdis₁,h2]
    linarith only [h3,h4]
  have hmeeting : (∑ e, ∑ f, meetingTerm edges x e f) = (∑ e, y e)^2 := by
    simp_rw [meetingTerm,if_pos (hcl _ _),← Finset.mul_sum,← Finset.sum_mul,← pow_two]
    rfl
  have hcost : gainReservedCliqueCost edges x =
      (∑ e, (((edges e).card : ℝ)*discount (edges e).card-1)*y e) +
      (∑ e, y e)^2 - (∑ e, ∑ f, overlapTerm edges x e f)+gainInternalReserve edges x := by
    unfold gainReservedCliqueCost cliqueCost internalCost
    simp only [if_true,Finset.sum_sub_distrib,hmeeting]
    ring
  change gainReservedCliqueCost edges x-(1-(∑ e, y e))/3 ≤
    2*u/3+(13/21-K*u)*v+(1/3+starSurcharge j-L*u)*w-1/3-A-B+w^2
  have hGap : (∑ e, y e)^2 - (∑ e, ∑ f, overlapTerm edges x e f)+gainInternalReserve edges x ≤
      -(A+B-w^2)-(K*u*v+L*u*w) := by linarith only [hsol,hweighted]
  have hFull : gainReservedCliqueCost edges x ≤
      u/3+(2/7)*v+starSurcharge j*w-(A+B-w^2)-(K*u*v+L*u*w) := by
    rw [hcost,add_sub_assoc,add_assoc]
    have H := add_le_add hsumA hGap
    exact H.trans_eq (by ring)
  apply (sub_le_sub_right hFull _).trans_eq
  rw [hm]
  ring

#print axioms gain_mixed_star_reserved_cost
end
end FKS
