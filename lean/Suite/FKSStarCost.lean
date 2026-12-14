import Suite.FKSHigh
import Suite.FKSStarMain

namespace FKS
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 500000

def starSurcharge (t : ℝ) : ℝ := (t-1)/(t^2-t+1)

theorem star_den_pos (t : ℝ) : 0 < t^2-t+1 := by
  nlinarith [sq_nonneg (t-1/2)]

theorem star_surcharge_nonneg {t : ℝ} (h : 1 ≤ t) : 0 ≤ starSurcharge t :=
  div_nonneg (sub_nonneg.mpr h) (star_den_pos t).le

theorem star_surcharge_anti {s t : ℝ} (hs : 2 ≤ s) (hst : s ≤ t) :
    starSurcharge t ≤ starSurcharge s := by
  unfold starSurcharge
  apply (div_le_div_iff₀ (star_den_pos t) (star_den_pos s)).mpr
  have h : 0 ≤ (t-s)*((s-1)*(t-1)-1) := by
    apply mul_nonneg (sub_nonneg.mpr hst)
    nlinarith [mul_nonneg (show 0 ≤ s-2 by linarith) (show 0 ≤ t-2 by linarith)]
  nlinarith only [h]

theorem star_discount_formula {k : ℕ} (hk : 1 ≤ k) :
    discount k = (k : ℝ)/((k:ℝ)^2-k+1) := by
  have hp : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  apply (eq_div_iff (ne_of_gt (star_den_pos (k:ℝ)))).mpr
  unfold discount
  rw [div_mul_eq_mul_div, div_eq_iff (ne_of_gt (rankFactor_pos hk))]
  unfold rankFactor
  field_simp [ne_of_gt hp] <;> ring

theorem star_card_surcharge {k : ℕ} (hk : 1 ≤ k) :
    (k : ℝ) * discount k - 1 = starSurcharge k := by
  rw [star_discount_formula hk]
  unfold starSurcharge
  field_simp [ne_of_gt (star_den_pos (k:ℝ))] <;> ring

theorem star_discount_nonneg {k : ℕ} (hk : 1 ≤ k) :
    0 ≤ discount k := by
  rw [star_discount_formula hk]
  exact div_nonneg (Nat.cast_nonneg _) (star_den_pos _).le

theorem star_discount_le {j k : ℕ} (hj : 1 ≤ j) (hjk : j ≤ k) :
    discount k ≤ discount j := by
  rw [star_discount_formula hj, star_discount_formula (hj.trans hjk)]
  apply (div_le_div_iff₀ (star_den_pos _) (star_den_pos _)).mpr
  have hj' : (1:ℝ) ≤ j := by exact_mod_cast hj
  have hjk' : (j:ℝ) ≤ k := by exact_mod_cast hjk
  have h : 0 ≤ ((k:ℝ)-j)*((j:ℝ)*k-1) := by
    apply mul_nonneg (sub_nonneg.mpr hjk')
    nlinarith [mul_nonneg (show 0 ≤ (j:ℝ)-1 by linarith) (show 0 ≤ (k:ℝ)-1 by linarith)]
  nlinarith only [h]

/-- Symmetric excess from reweighting the two orientations of a meeting pair. -/
def rankExcess (i j : ℕ) : ℝ :=
  discount i / discount j + discount j / discount i - 2

def rankCredit (j : ℕ) : ℝ := min 1 (rankExcess 2 j)

theorem rankExcess_nonneg {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) :
    0 ≤ rankExcess i j := by
  have hi' : 0 < discount i := div_pos one_pos (rankFactor_pos hi)
  have hj' : 0 < discount j := div_pos one_pos (rankFactor_pos hj)
  apply (mul_le_mul_right (mul_pos hi' hj')).mp
  have H : rankExcess i j * (discount i * discount j) =
      (discount i - discount j)^2 := by
    unfold rankExcess
    field_simp [ne_of_gt hi',ne_of_gt hj']
    <;> ring
  rw [zero_mul,H]
  exact sq_nonneg _

theorem rankExcess_two_mono {j k : ℕ} (hj : 2 ≤ j) (hjk : j ≤ k) :
    rankExcess 2 j ≤ rankExcess 2 k := by
  let a := discount 2
  let b := discount j
  let c := discount k
  have ha : 0 < a := by norm_num [a,discount,rankFactor]
  have hb : 0 < b := div_pos one_pos (rankFactor_pos (by omega))
  have hc : 0 < c := div_pos one_pos (rankFactor_pos (by omega))
  have hba : b ≤ a := star_discount_le (by decide) hj
  have hcb : c ≤ b := star_discount_le (by omega) hjk
  have hbc : b*c ≤ a*a :=
    (mul_le_mul_of_nonneg_left (hcb.trans hba) hb.le).trans
      (mul_le_mul_of_nonneg_right hba ha.le)
  have hpos := mul_pos (mul_pos ha hb) hc
  have H : (rankExcess 2 k-rankExcess 2 j)*(a*b*c) = (b-c)*(a*a-b*c) := by
    change (a/c+c/a-2-(a/b+b/a-2))*(a*b*c) = _
    field_simp [ne_of_gt ha,ne_of_gt hb,ne_of_gt hc]
    <;> ring
  have hh : 0 ≤ (rankExcess 2 k-rankExcess 2 j)*(a*b*c) := by
    rw [H]
    exact mul_nonneg (sub_nonneg.mpr hcb) (sub_nonneg.mpr hbc)
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_left hh hpos)

theorem rankCredit_nonneg {j : ℕ} (hj : 1 ≤ j) : 0 ≤ rankCredit j :=
  le_min (by norm_num) (rankExcess_nonneg (by decide) hj)

theorem rankCredit_values :
    rankCredit 2 = 0 ∧ rankCredit 3 = 25/126 ∧ rankCredit 4 = 49/78 ∧
      ∀ j, 5 ≤ j → rankCredit j = 1 := by
  refine ⟨by norm_num [rankCredit,rankExcess,discount,rankFactor],
    by norm_num [rankCredit,rankExcess,discount,rankFactor],
    by norm_num [rankCredit,rankExcess,discount,rankFactor], ?_⟩
  intro j hj
  exact min_eq_left ((show (1:ℝ) ≤ rankExcess 2 5 by
    norm_num [rankExcess,discount,rankFactor]).trans (rankExcess_two_mono (by decide) hj))

variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]

/-- An oriented table of pair charges can use the symmetric excess once per pair.
The budget includes the complete uncharged overlap moment. -/
theorem weighted_overlap_charges (edges : E → Finset V) (x : E → ℝ) (C : E → E → ℝ)
    (hx : ∀ e, 0 ≤ x e) (hmin : ∀ e, 1 ≤ (edges e).card)
    (hcl : ∀ e f, (edges e ∩ edges f).Nonempty)
    (hcharge : ∀ e f, C e f + C f e ≤ rankExcess (edges e).card (edges f).card) :
    Moments edges (edgeMass edges x) +
      (∑ e, ∑ f, C e f * edgeMass edges x e * edgeMass edges x f)
        ≤ ∑ e, ∑ f, overlapTerm edges x e f := by
  let y := edgeMass edges x
  let W (e f : E) := overlap edges e f * y e * y f
  let D (e f : E) := C e f * y e * y f
  let H (e f : E) := overlapTerm edges x e f
  have hg (e : E) : 0 < discount (edges e).card := div_pos one_pos (rankFactor_pos (hmin e))
  have hy (e : E) : 0 ≤ y e := mul_nonneg (hg e).le (hx e)
  have Hrw (e f : E) : H e f = (discount (edges e).card / discount (edges f).card) * W e f := by
    simp only [H,overlapTerm,W,y,edgeMass]
    field_simp [ne_of_gt (hg f)] <;> ring
  have Hsym (e f : E) : W f e = W e f := by
    simp only [W,overlap,Finset.inter_comm (edges f) (edges e)]
    ring
  have point (e f : E) : 2*W e f + D e f+D f e ≤ H e f+H f e := by
    have hCard : 1 ≤ overlap edges e f := by
      change (1 : ℝ) ≤ ((edges e ∩ edges f).card : ℝ)
      exact_mod_cast (Finset.card_pos.mpr (hcl e f))
    have hA := rankExcess_nonneg (hmin e) (hmin f)
    have hR := mul_le_mul_of_nonneg_left hCard hA
    rw [mul_one,mul_comm] at hR
    have hB := mul_le_mul_of_nonneg_right ((hcharge e f).trans hR) (mul_nonneg (hy e) (hy f))
    rw [Hrw e f,Hrw f e,Hsym e f]
    dsimp only [D,W]
    unfold rankExcess at hB
    linarith only [hB]
  have hsum := Finset.sum_le_sum (fun e (_ : e ∈ (Finset.univ : Finset E)) =>
    Finset.sum_le_sum (fun f (_ : f ∈ (Finset.univ : Finset E)) => point e f))
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  have swap (p : E → E → ℝ) : (∑ e, ∑ f, p f e) = (∑ e, ∑ f, p e f) :=
    Finset.sum_comm
  rw [swap D,swap H] at hsum
  have hm : Moments edges y = ∑ e, ∑ f, W e f := by
    unfold Moments pointMass
    simpa only [W, ← overlap_dot] using gram_sum_of_squares (incidence edges) y
  rw [← hm] at hsum
  change Moments edges y + (∑ e, ∑ f, D e f) ≤ ∑ e, ∑ f, H e f
  linarith only [hsum]

/-- Equation (star) of the source, for an actual intersecting mixed clique.
The three index sets are the size-two edges, the larger edges through the
center, and the edges avoiding it. The charged overlap loss is proved from
these actual edge sets; it is not an additional scalar premise. -/
theorem mixed_star_cost (edges : E → Finset V) (x : E → ℝ) (c : V)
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
    cliqueCost edges x-(1-(∑ e, y e))/3 ≤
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
  have hweighted := weighted_overlap_charges edges x C hx.1 hmin hcl hC
  change Moments edges y+(∑ e, ∑ f, C e f*y e*y f) ≤ _ at hweighted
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
  have hcost : cliqueCost edges x =
      (∑ e, (((edges e).card : ℝ)*discount (edges e).card-1)*y e) +
      (∑ e, y e)^2 - (∑ e, ∑ f, overlapTerm edges x e f) := by
    unfold cliqueCost internalCost
    simp only [if_true,Finset.sum_sub_distrib,hmeeting]
    ring
  change cliqueCost edges x-(1-(∑ e, y e))/3 ≤
    2*u/3+(13/21-K*u)*v+(1/3+starSurcharge j-L*u)*w-1/3-A-B+w^2
  have hGap : (∑ e, y e)^2 - (∑ e, ∑ f, overlapTerm edges x e f) ≤
      -(A+B-w^2)-(K*u*v+L*u*w) := by linarith only [hsol,hweighted]
  have hFull : cliqueCost edges x ≤
      u/3+(2/7)*v+starSurcharge j*w-(A+B-w^2)-(K*u*v+L*u*w) := by
    rw [hcost,add_sub_assoc]
    have H := add_le_add hsumA hGap
    exact H.trans_eq (by ring)
  apply (sub_le_sub_right hFull _).trans_eq
  rw [hm]
  ring

#print axioms rankCredit_values
#print axioms weighted_overlap_charges
#print axioms mixed_star_cost
end
end FKS
