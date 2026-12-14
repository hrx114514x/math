import Suite.FKSGroupGainMixedReserve
import Suite.FKSStarTwoThree
import Suite.FKSStarLargeActual
import Suite.FKSStarQActual
import Suite.FKSStarFourActual

namespace FKS
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
variable {V E : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]

theorem gain_mixed_star_two_three (edges : E → Finset V) (x : E → ℝ) (c : V)
    (two large avoid : Finset E) (leaf : E → V)
    (hx : Feasible edges x) (hcl : ∀ e f, (edges e ∩ edges f).Nonempty)
    (hpart : two ∪ large ∪ avoid = Finset.univ)
    (h₂ : ∀ e ∈ two, (edges e).card = 2 ∧ ({c,leaf e} : Finset V) = edges e)
    (h₃ : ∀ e ∈ large, 3 ≤ (edges e).card ∧ c ∈ edges e)
    (ha : ∀ e ∈ avoid, 3 ≤ (edges e).card ∧ c ∉ edges e)
    (hinj : Set.InjOn leaf (two : Set E)) (ht₁ : 2 ≤ two.card) (ht₂ : two.card ≤ 3) :
    gainReservedCliqueCost edges x ≤ (1-(∑ e, edgeMass edges x e))/3-1/1000 := by
  let y := edgeMass edges x
  let u := ∑ e ∈ two, y e
  let v := ∑ e ∈ large, y e
  let w := ∑ e ∈ avoid, y e
  let a := starLoad edges y c (two ∪ large)
  let b := starLoad edges y c avoid
  let A := ∑ z, (a z)^2
  let B := ∑ z, (b z)^2
  let C := ∑ z, a z*b z
  let t : ℝ := two.card
  let G := gainReservedCliqueCost edges x-(1-(∑ e, y e))/3
  have ht0 : two.Nonempty := Finset.card_pos.mp (by omega)
  have Ht : (2:ℝ) ≤ t := by change (2:ℝ) ≤ (two.card : ℝ); exact_mod_cast ht₁
  have Ht' : t ≤ 3 := by change (two.card : ℝ) ≤ (3:ℝ); exact_mod_cast ht₂
  have hCenter (e : E) (he : e ∈ two) : (edges e).card = 2 ∧ c ∈ edges e := by
    refine ⟨(h₂ e he).1,?_⟩
    rw [← (h₂ e he).2]
    simp
  have ht (e : E) (he : e ∈ two) : leaf e ≠ c ∧ leaf e ∈ edges e := by
    rw [← (h₂ e he).2]
    refine ⟨?_,by simp⟩
    intro H
    have h := (h₂ e he).1
    rw [← (h₂ e he).2,H] at h
    simp at h
  have hs (e : E) (he : e ∈ two ∪ large) : c ∈ edges e := by
    rcases Finset.mem_union.mp he with he | he
    · exact (hCenter e he).2
    · exact (h₃ e he).2
  have hdis₁ : Disjoint two large := Finset.disjoint_left.mpr (fun e he hf => by
    have a := (h₂ e he).1
    have b := (h₃ e hf).1
    omega)
  have hdis₂ : Disjoint (two ∪ large) avoid := Finset.disjoint_left.mpr (fun e he hf => (ha e hf).2 (hs e he))
  have cover (e : E) (he : e ∈ avoid) (f : E) (hf : f ∈ two) : leaf f ∈ edges e := by
    obtain ⟨z,hz⟩ := hcl e f
    obtain ⟨h1,h2⟩ := Finset.mem_inter.mp hz
    rw [← (h₂ f hf).2] at h2
    have hc : z = c ∨ z = leaf f := by simpa using h2
    rcases hc with (rfl | rfl)
    · exact ((ha e he).2 h1).elim
    · exact h1
  have hy (e : E) : 0 ≤ y e := by
    have hn : 1 ≤ (edges e).card := Finset.card_pos.mpr (by
      obtain ⟨p,hp⟩ := hcl e e
      exact ⟨p,(Finset.mem_inter.mp hp).1⟩)
    exact mul_nonneg (star_discount_nonneg hn) (hx.1 e)
  have hc := star_center_capacity edges x hx c two large hdis₁ hCenter h₃
  change 0 ≤ u ∧ u ≤ 2/3 ∧ 0 ≤ v ∧ v ≤ (9/14)*(2/3-u) at hc
  obtain ⟨hu,hu',hv,hv'⟩ := hc
  have hw : 0 ≤ w := Finset.sum_nonneg (fun e _ => hy e)
  have hj : max 3 two.card = 3 := max_eq_left ht₂
  have hw' : w ≤ 3/7 := by
    have hh := star_leaf_capacity edges x hx two avoid leaf ht0
      (Finset.disjoint_left.mpr (fun e he hf => (Finset.disjoint_left.mp hdis₂)
        (Finset.mem_union_left _ he) hf))
      (fun e he => ⟨(h₂ e he).1,(ht e he).2⟩) hinj (fun e he => ⟨(ha e he).1, cover e he⟩)
    change w ≤ discount (max 3 two.card)*(1-3*u/(2*t)) at hh
    rw [hj] at hh
    have H : 0 ≤ 3*u/(2*t) := div_nonneg (by linarith) (by linarith)
    norm_num [discount,rankFactor] at hh
    linarith only [hh,H]
  have hAB : (∑ e ∈ two, (y e)^2) ≤ A ∧ t*w^2 ≤ B :=
    star_leaf_loads edges y c (two ∪ large) avoid two leaf hy
      Finset.subset_union_left hinj ht cover
  have hA : u^2/3 ≤ A := by
    have hT0 : 0 < t := by linarith
    have H : u^2/3 ≤ u^2/t := by
      apply (div_le_div_iff₀ (by norm_num) hT0).mpr
      exact mul_le_mul_of_nonneg_left Ht' (sq_nonneg u)
    exact H.trans ((star_leaf_square_average two y ht0).trans hAB.1)
  have hB : 2*w^2 ≤ B := (mul_le_mul_of_nonneg_right Ht (sq_nonneg w)).trans hAB.2
  have hC : (u+v)*w ≤ C := by
    have H := star_cross_load edges y c (two ∪ large) avoid hy (by
      intro e he f hf
      obtain ⟨z,hz⟩ := hcl e f
      exact ⟨z,hz,fun h => (ha f hf).2 (h ▸ (Finset.mem_inter.mp hz).2)⟩)
    rw [Finset.sum_union hdis₁] at H
    exact H
  have hCost := gain_mixed_star_reserved_cost edges x c two large avoid leaf hx hcl hpart h₂ h₃ ha hinj
  change G ≤ 2*u/3+(13/21-(25/126)*u)*v+
    (1/3+starSurcharge ((max 3 two.card : ℕ):ℝ)-rankCredit (max 3 two.card)*u)*w-1/3-A-B+w^2 at hCost
  rw [hj,rankCredit_values.2.1] at hCost
  norm_num [starSurcharge] at hCost
  have hSmall (θ : ℝ) (hθ : 0 ≤ θ) (hθ' : θ ≤ 1) (useB : Bool) :
      G ≤ starSmallValue u v w θ useB := by
    have hT : 0 ≤ 1-θ^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hθ') (show 0 ≤ 1+θ by linarith)]
    have H := mul_le_mul_of_nonneg_left hC (show 0 ≤ 2*θ by linarith)
    cases useB
    · have hh := star_square_complete a b θ
      have hh' := mul_le_mul_of_nonneg_left hA hT
      change (1-θ^2)*A+2*θ*C ≤ A+B at hh
      simp [starSmallValue]
      nlinarith only [hh,hh',H,hCost]
    · have hh := star_square_complete b a θ
      have hh' := mul_le_mul_of_nonneg_left hB hT
      simp_rw [mul_comm (b _) (a _)] at hh
      change (1-θ^2)*B+2*θ*C ≤ B+A at hh
      simp [starSmallValue]
      nlinarith only [hh,hh',H,hCost]
  have H : G ≤ -(1:ℝ)/1000 := by
    rcases small_star_rows u v w hu hu' hv hv' hw hw' with h | h | h
    · exact (hSmall (12/25) (by norm_num) (by norm_num) false).trans h.2
    · exact (hSmall (7/10) (by norm_num) (by norm_num) false).trans h.2.2
    · exact (hSmall (19/25) (by norm_num) (by norm_num) true).trans h.2
  dsimp [G,y] at H
  linarith only [H]

theorem gain_mixed_star_large_residual (edges : E → Finset V) (x : E → ℝ) (c : V)
    (two large avoid : Finset E) (leaf : E → V) (rank : E → ℕ)
    (hx : Feasible edges x) (hcl : ∀ e f, (edges e ∩ edges f).Nonempty)
    (hpart : two ∪ large ∪ avoid = Finset.univ)
    (h₂ : ∀ e ∈ two, (edges e).card = 2 ∧ ({c,leaf e} : Finset V) = edges e)
    (h₃ : ∀ e ∈ large, 3 ≤ (edges e).card ∧ c ∈ edges e)
    (ha : ∀ e ∈ avoid, 3 ≤ (edges e).card ∧ c ∉ edges e)
    (hinj : Set.InjOn leaf (two : Set E)) (ht : 5 ≤ two.card)
    (hrank : ∀ e ∈ two, 2 ≤ rank e) :
    let y := edgeMass edges x
    let w := ∑ e ∈ avoid, y e
    let D := ∑ e ∈ two, rankCredit (rank e)*y e
    let m := max 4 (two.filter (fun e => rank e < 5)).card
    gainReservedCliqueCost edges x-(1-(∑ e, y e))/3 ≤ (1/3-w)*(D+((m:ℝ)-4)/(3*(m:ℝ))) := by
  dsimp only
  let y := edgeMass edges x
  let u := ∑ e ∈ two, y e
  let v := ∑ e ∈ large, y e
  let w := ∑ e ∈ avoid, y e
  let t : ℝ := two.card
  let cheap := two.filter (fun e => rank e < 5)
  let expensive := two.filter (fun e => 5 ≤ rank e)
  let M : ℝ := (max 4 cheap.card : ℕ)
  let D₀ := ∑ e ∈ expensive, y e
  let D := ∑ e ∈ two, rankCredit (rank e)*y e
  let A := ∑ z, (starLoad edges y c (two ∪ large) z)^2
  let B := ∑ z, (starLoad edges y c avoid z)^2
  let G := gainReservedCliqueCost edges x-(1-(∑ e, y e))/3
  have hT : (5:ℝ) ≤ t := by
    change (5:ℝ) ≤ (two.card:ℝ)
    exact_mod_cast ht
  have hM : (4:ℝ) ≤ M := by
    change (4:ℝ) ≤ ((max 4 cheap.card : ℕ):ℝ)
    exact_mod_cast (le_max_left 4 cheap.card)
  have hMt : M ≤ t := by
    change ((max 4 cheap.card : ℕ):ℝ) ≤ (two.card:ℝ)
    exact_mod_cast (max_le (by omega : 4 ≤ two.card)
      (Finset.card_le_card (Finset.filter_subset _ _)) : max 4 cheap.card ≤ two.card)
  have hc₂ (e : E) (he : e ∈ two) : c ∈ edges e := by rw [←(h₂ e he).2]; simp
  have hc (e : E) (he : e ∈ two ∪ large) : c ∈ edges e :=
    (Finset.mem_union.mp he).elim (hc₂ e) (fun he => (h₃ e he).2)
  have ht' : two.Nonempty := Finset.card_pos.mp (by omega)
  have hl (e : E) (he : e ∈ two) : leaf e ≠ c ∧ leaf e ∈ edges e := by
    rw [←(h₂ e he).2]
    refine ⟨?_,by simp⟩
    intro H
    have hh := (h₂ e he).1
    rw [←(h₂ e he).2,H] at hh
    simp at hh
  have cover (e : E) (he : e ∈ avoid) (f : E) (hf : f ∈ two) : leaf f ∈ edges e := by
    obtain ⟨p,hp⟩ := hcl e f
    obtain ⟨h1,h2⟩ := Finset.mem_inter.mp hp
    rw [←(h₂ f hf).2] at h2
    have hp' : p = c ∨ p = leaf f := by simpa using h2
    rcases hp' with rfl | rfl
    · exact ((ha e he).2 h1).elim
    · exact h1
  have hy (e : E) : 0 ≤ y e := by
    have hn : 1 ≤ (edges e).card := Finset.card_pos.mpr (by
      obtain ⟨p,hp⟩ := hcl e e
      exact ⟨p,(Finset.mem_inter.mp hp).1⟩)
    exact mul_nonneg (star_discount_nonneg hn) (hx.1 e)
  have hd : Disjoint two large := Finset.disjoint_left.mpr (fun e he hf => by
    have h1 := (h₂ e he).1
    have h2 := (h₃ e hf).1
    omega)
  have ⟨hu,hu',_,hv⟩ := star_center_capacity edges x hx c two large hd
    (fun e he => ⟨(h₂ e he).1,hc₂ e he⟩) h₃
  change 0 ≤ u at hu
  change u ≤ 2/3 at hu'
  change v ≤ (9/14)*(2/3-u) at hv
  have hw : 0 ≤ w := Finset.sum_nonneg (fun e _ => hy e)
  have hD₀ : 0 ≤ D₀ := Finset.sum_nonneg (fun e _ => hy e)
  have jEq : max 3 two.card = two.card := max_eq_right (by omega)
  have hw' : w < 1/3 := by
    have H := star_leaf_capacity edges x hx two avoid leaf ht'
      (Finset.disjoint_left.mpr (fun e he hf => (ha e hf).2 (hc₂ e he)))
      (fun e he => ⟨(h₂ e he).1,(hl e he).2⟩) hinj (fun e he => ⟨(ha e he).1,cover e he⟩)
    change w ≤ discount (max 3 two.card)*(1-3*u/(2*t)) at H
    rw [jEq] at H
    have H0 : 0 ≤ 3*u/(2*t) := div_nonneg (by linarith) (by linarith)
    have hgt := star_discount_le (by decide : 1 ≤ 5) ht
    have hg0 := star_discount_nonneg (by omega : 1 ≤ two.card)
    have HH := mul_le_mul_of_nonneg_left (show 1-3*u/(2*t) ≤ 1 by linarith) hg0
    have H3 : discount 5 < 1/3 := by norm_num [discount,rankFactor]
    exact (H.trans (HH.trans_eq (mul_one _))).trans_lt (hgt.trans_lt H3)
  have hUV : (∑ e ∈ cheap, y e) = u-D₀ := by
    have H := Finset.sum_filter_add_sum_filter_not (s := two) (p := fun e => rank e < 5) (f := y)
    simpa only [cheap,expensive,u,D₀,not_lt,eq_sub_iff_add_eq] using H
  have hD : D₀ ≤ D := by
    calc
      _ = ∑ e ∈ expensive, rankCredit (rank e)*y e := by
        apply Finset.sum_congr rfl
        intro e he
        rw [rankCredit_values.2.2.2 _ (Finset.mem_filter.mp he).2,one_mul]
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun e he _ => mul_nonneg (rankCredit_nonneg ((by decide : 1 ≤ 2).trans (hrank e he))) (hy e))
  have hab := star_leaf_loads edges y c (two ∪ large) avoid two leaf hy
    Finset.subset_union_left hinj hl cover
  change (∑ e ∈ two, (y e)^2) ≤ A ∧ t*w^2 ≤ B at hab
  have hSA : (u-D₀)^2/M ≤ A := by
    have H := Finset.sum_mul_sq_le_sq_mul_sq cheap (fun _ : E => (1:ℝ)) y
    simp only [one_mul,one_pow,Finset.sum_const,nsmul_eq_mul,mul_one,hUV] at H
    have HH : (∑ e ∈ cheap, (y e)^2) ≤ A :=
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun e _ _ => sq_nonneg (y e))).trans hab.1
    have H' : ((cheap.card):ℝ) ≤ M := by
      change (cheap.card:ℝ) ≤ ((max 4 cheap.card : ℕ):ℝ)
      exact_mod_cast (le_max_right 4 cheap.card)
    apply (div_le_iff₀ (by linarith)).mpr
    have NN : 0 ≤ ∑ e ∈ cheap, (y e)^2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    exact H.trans ((mul_le_mul_of_nonneg_right H' NN).trans
      ((mul_le_mul_of_nonneg_left HH (by linarith : 0 ≤ M)).trans_eq (mul_comm M A)))
  have hs₁ : starSurcharge t ≤ 1/t := by
    unfold starSurcharge
    apply (div_le_div_iff₀ (star_den_pos _) (by linarith)).mpr
    ring_nf
    linarith
  have hs : starSurcharge t ≤ 4/(3*M) := hs₁.trans (by
    apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
    linarith only [hMt,hT])
  have H := gain_mixed_star_reserved_cost edges x c two large avoid leaf hx hcl hpart h₂ h₃ ha hinj
  change G ≤ 2*u/3+(13/21-(25/126)*u)*v+
    (1/3+starSurcharge ((max 3 two.card : ℕ):ℝ)-rankCredit (max 3 two.card)*u)*w-1/3-A-B+w^2 at H
  rw [jEq,rankCredit_values.2.2.2 _ ht,one_mul] at H
  have H₂ : G ≤ 2*u/3+(13/21-(25/126)*u)*v+(1/3+starSurcharge t-u)*w-
      1/3-(u-D₀)^2/M-(t-1)*w^2 := by
    change G ≤ 2*u/3+(13/21-(25/126)*u)*v+(1/3+starSurcharge t-u)*w-1/3-A-B+w^2 at H
    nlinarith only [H,hSA,hab.2]
  exact (star_residual_large u v w D₀ M t (starSurcharge t) G hu hu' hw hD₀ hM hMt hT hv hs H₂).trans
    (mul_le_mul_of_nonneg_left (add_le_add_right hD _) (sub_nonneg.mpr hw'.le))

theorem gain_mixed_star_q_residual (edges : E → Finset V) (x : E → ℝ) (c : V)
    (two large avoid : Finset E) (leaf : E → V) (rank : E → ℕ)
    (hx : Feasible edges x) (hcl : ∀ e f, (edges e ∩ edges f).Nonempty)
    (hpart : two ∪ large ∪ avoid = Finset.univ)
    (h₂ : ∀ e ∈ two, (edges e).card = 2 ∧ ({c,leaf e} : Finset V) = edges e)
    (h₃ : ∀ e ∈ large, 3 ≤ (edges e).card ∧ c ∈ edges e)
    (ha : ∀ e ∈ avoid, 3 ≤ (edges e).card ∧ c ∉ edges e)
    (hinj : Set.InjOn leaf (two : Set E)) (ht : 5 ≤ two.card)
    (hrank : ∀ e ∈ two, 2 ≤ rank e) :
    let y := edgeMass edges x
    let w := ∑ e ∈ avoid, y e
    let D := ∑ e ∈ two, rankCredit (rank e)*y e
    let t : ℝ := two.card
    let q : ℝ := (two.filter (fun e => rank e = 2)).card
    let R := max 0 ((t-4)/(3*t)-2*(25/126)*(t-q)/(3*t)+(25/126)^2*q*(t-q)/(12*t))
    gainReservedCliqueCost edges x-(1-(∑ e, y e))/3 ≤ (1/3-w)*(D+R) := by
  dsimp only
  let y := edgeMass edges x
  let u := ∑ e ∈ two, y e
  let v := ∑ e ∈ large, y e
  let w := ∑ e ∈ avoid, y e
  let t : ℝ := two.card
  let D := ∑ e ∈ two, rankCredit (rank e)*y e
  let A := ∑ z, (starLoad edges y c (two ∪ large) z)^2
  let B := ∑ z, (starLoad edges y c avoid z)^2
  let G := gainReservedCliqueCost edges x-(1-(∑ e, y e))/3
  let V₀ := ∑ e ∈ two, (y e-u/t)^2
  have hT : (5:ℝ) ≤ t := by
    change (5:ℝ) ≤ (two.card:ℝ)
    exact_mod_cast ht
  have htp : 0 < t := by linarith only [hT]
  have hc₂ (e : E) (he : e ∈ two) : c ∈ edges e := by rw [←(h₂ e he).2]; simp
  have hc (e : E) (he : e ∈ two ∪ large) : c ∈ edges e :=
    (Finset.mem_union.mp he).elim (hc₂ e) (fun he => (h₃ e he).2)
  have ht' : two.Nonempty := Finset.card_pos.mp (by omega)
  have hl (e : E) (he : e ∈ two) : leaf e ≠ c ∧ leaf e ∈ edges e := by
    rw [←(h₂ e he).2]
    refine ⟨?_,by simp⟩
    intro H
    have hh := (h₂ e he).1
    rw [←(h₂ e he).2,H] at hh
    simp at hh
  have cover (e : E) (he : e ∈ avoid) (f : E) (hf : f ∈ two) : leaf f ∈ edges e := by
    obtain ⟨p,hp⟩ := hcl e f
    obtain ⟨h1,h2⟩ := Finset.mem_inter.mp hp
    rw [←(h₂ f hf).2] at h2
    have hp' : p = c ∨ p = leaf f := by simpa using h2
    rcases hp' with rfl | rfl
    · exact ((ha e he).2 h1).elim
    · exact h1
  have hy (e : E) : 0 ≤ y e := by
    have hn : 1 ≤ (edges e).card := Finset.card_pos.mpr (by
      obtain ⟨p,hp⟩ := hcl e e
      exact ⟨p,(Finset.mem_inter.mp hp).1⟩)
    exact mul_nonneg (star_discount_nonneg hn) (hx.1 e)
  have hd : Disjoint two large := Finset.disjoint_left.mpr (fun e he hf => by
    have h1 := (h₂ e he).1
    have h2 := (h₃ e hf).1
    omega)
  have ⟨hu,hu',_,hv⟩ := star_center_capacity edges x hx c two large hd
    (fun e he => ⟨(h₂ e he).1,hc₂ e he⟩) h₃
  change 0 ≤ u at hu
  change u ≤ 2/3 at hu'
  change v ≤ (9/14)*(2/3-u) at hv
  have hw : 0 ≤ w := Finset.sum_nonneg (fun e _ => hy e)
  have jEq : max 3 two.card = two.card := max_eq_right (by omega)
  have hw' : w < 1/3 := by
    have H := star_leaf_capacity edges x hx two avoid leaf ht'
      (Finset.disjoint_left.mpr (fun e he hf => (ha e hf).2 (hc₂ e he)))
      (fun e he => ⟨(h₂ e he).1,(hl e he).2⟩) hinj (fun e he => ⟨(ha e he).1,cover e he⟩)
    change w ≤ discount (max 3 two.card)*(1-3*u/(2*t)) at H
    rw [jEq] at H
    have H0 : 0 ≤ 3*u/(2*t) := div_nonneg (by linarith) (by linarith)
    have hgt := star_discount_le (by decide : 1 ≤ 5) ht
    have hg0 := star_discount_nonneg (by omega : 1 ≤ two.card)
    have HH := mul_le_mul_of_nonneg_left (show 1-3*u/(2*t) ≤ 1 by linarith) hg0
    have H3 : discount 5 < 1/3 := by norm_num [discount,rankFactor]
    exact (H.trans (HH.trans_eq (mul_one _))).trans_lt (hgt.trans_lt H3)
  have hab := star_leaf_loads edges y c (two ∪ large) avoid two leaf hy
    Finset.subset_union_left hinj hl cover
  change (∑ e ∈ two, (y e)^2) ≤ A ∧ t*w^2 ≤ B at hab
  have Hvar := leaf_variance_decompose two y ht'
  change (∑ e ∈ two, (y e)^2) = u^2/t+V₀ at Hvar
  rw [Hvar] at hab
  have hSA : 1/t*u^2+V₀ ≤ A := by
    have H : 1/t*u^2 = u^2/t := by ring
    rw [H]
    exact hab.1
  have hSB : 5*w^2 ≤ B := (mul_le_mul_of_nonneg_right hT (sq_nonneg w)).trans hab.2
  have hs₁ : starSurcharge t ≤ 1/t := by
    unfold starSurcharge
    apply (div_le_div_iff₀ (star_den_pos _) htp).mpr
    ring_nf
    linarith
  have hs : starSurcharge t ≤ (4/3)*(1/t) := hs₁.trans (by
    have H : 0 ≤ 1/t := div_nonneg one_pos.le htp.le
    linarith only [H])
  have H := gain_mixed_star_reserved_cost edges x c two large avoid leaf hx hcl hpart h₂ h₃ ha hinj
  change G ≤ 2*u/3+(13/21-(25/126)*u)*v+
    (1/3+starSurcharge ((max 3 two.card : ℕ):ℝ)-rankCredit (max 3 two.card)*u)*w-1/3-A-B+w^2 at H
  rw [jEq,rankCredit_values.2.2.2 _ ht,one_mul] at H
  have H₂ : G ≤ 2*u/3+(13/21-(25/126)*u)*v+(1/3+starSurcharge t-u)*w-
      1/3-(1/t)*u^2-V₀-4*w^2 := by
    change G ≤ 2*u/3+(13/21-(25/126)*u)*v+(1/3+starSurcharge t-u)*w-1/3-A-B+w^2 at H
    linarith only [H,hSA,hSB]
  have HB := star_residual_variance u v w (1/t) (starSurcharge t) G V₀ hu hu' hw hw'
    (div_nonneg one_pos.le htp.le) (one_div_le_one_div_of_le (by norm_num) hT)
    (Finset.sum_nonneg (fun e _ => sq_nonneg _)) hv hs H₂
  have hr : 1/3-(4/3)*(1/t) = (t-4)/(3*t) := by
    field_simp [ne_of_gt htp]
    <;> ring
  rw [hr] at HB
  have HX := covered_rank_q_residual two y rank (G/(1/3-w)) ht' (fun e _ => hy e) hrank hu' HB
  change G ≤ (1/3-w)*(D+_)
  rw [mul_comm (1/3-w)]
  apply (div_le_iff₀ (sub_pos.mpr hw')).mp
  change G / (1/3-w) ≤ (∑ e ∈ two, rankCredit (rank e) * y e) + _
  dsimp only at HX
  linarith only [HX]

theorem gain_mixed_star_four_envelope (edges : E → Finset V) (x : E → ℝ) (c : V)
    (two large avoid : Finset E) (leaf : E → V)
    (hx : Feasible edges x) (hcl : ∀ e f, (edges e ∩ edges f).Nonempty)
    (hpart : two ∪ large ∪ avoid = Finset.univ)
    (h₂ : ∀ e ∈ two, (edges e).card = 2 ∧ ({c,leaf e} : Finset V) = edges e)
    (h₃ : ∀ e ∈ large, 3 ≤ (edges e).card ∧ c ∈ edges e)
    (ha : ∀ e ∈ avoid, 3 ≤ (edges e).card ∧ c ∉ edges e)
    (hinj : Set.InjOn leaf (two : Set E)) (ht : two.card = 4) :
    let y := edgeMass edges x
    let u := ∑ e ∈ two, y e
    let w := ∑ e ∈ avoid, y e
    let G := gainReservedCliqueCost edges x-(1-(∑ e, y e))/3
    0 ≤ u ∧ u ≤ 2/3 ∧ 0 ≤ w ∧ w < 1/3 ∧
      G ≤ LeanSuite.FKSFourLeaf.envelope u w-∑ e ∈ two, (y e)^2 := by
  dsimp only
  let y := edgeMass edges x
  let u := ∑ e ∈ two, y e
  let v := ∑ e ∈ large, y e
  let w := ∑ e ∈ avoid, y e
  let A := ∑ z, (starLoad edges y c (two ∪ large) z)^2
  let B := ∑ z, (starLoad edges y c avoid z)^2
  let G := gainReservedCliqueCost edges x-(1-(∑ e, y e))/3
  have hc (e : E) (he : e ∈ two) : c ∈ edges e := by rw [← (h₂ e he).2]; simp
  have ht' : two.Nonempty := Finset.card_pos.mp (by omega)
  have hl (e : E) (he : e ∈ two) : leaf e ≠ c ∧ leaf e ∈ edges e := by
    rw [← (h₂ e he).2]
    refine ⟨?_,by simp⟩
    intro H
    have hh := (h₂ e he).1
    rw [← (h₂ e he).2,H] at hh
    simp at hh
  have cover (e : E) (he : e ∈ avoid) (f : E) (hf : f ∈ two) : leaf f ∈ edges e := by
    obtain ⟨p,hp⟩ := hcl e f
    obtain ⟨h1,h2⟩ := Finset.mem_inter.mp hp
    rw [← (h₂ f hf).2] at h2
    have hp' : p = c ∨ p = leaf f := by simpa using h2
    rcases hp' with rfl | rfl
    · exact ((ha e he).2 h1).elim
    · exact h1
  have hy (e : E) : 0 ≤ y e := by
    have hn : 1 ≤ (edges e).card := Finset.card_pos.mpr (by
      obtain ⟨p,hp⟩ := hcl e e
      exact ⟨p,(Finset.mem_inter.mp hp).1⟩)
    exact mul_nonneg (star_discount_nonneg hn) (hx.1 e)
  have hd : Disjoint two large := Finset.disjoint_left.mpr (fun e he hf => by
    have h1 := (h₂ e he).1
    have h2 := (h₃ e hf).1
    omega)
  have cap := star_center_capacity edges x hx c two large hd
    (fun e he => ⟨(h₂ e he).1,hc e he⟩) h₃
  change 0 ≤ u ∧ u ≤ 2/3 ∧ 0 ≤ v ∧ v ≤ (9/14)*(2/3-u) at cap
  obtain ⟨hu,hu',_,hv⟩ := cap
  have hw : 0 ≤ w := Finset.sum_nonneg (fun e _ => hy e)
  have H := star_leaf_capacity edges x hx two avoid leaf ht'
    (Finset.disjoint_left.mpr (fun e he hf => (ha e hf).2 (hc e he)))
    (fun e he => ⟨(h₂ e he).1,(hl e he).2⟩) hinj (fun e he => ⟨(ha e he).1,cover e he⟩)
  change w ≤ discount (max 3 two.card)*(1-3*u/(2*(two.card:ℝ))) at H
  norm_num [ht,discount,rankFactor] at H
  have hw' : w < 1/3 := by linarith only [H,hu]
  have hab := star_leaf_loads edges y c (two ∪ large) avoid two leaf hy
    Finset.subset_union_left hinj hl cover
  change (∑ e ∈ two, (y e)^2) ≤ A ∧ (two.card:ℝ)*w^2 ≤ B at hab
  have hB : 4*w^2 ≤ B := by simpa [ht] using hab.2
  have H := gain_mixed_star_reserved_cost edges x c two large avoid leaf hx hcl hpart h₂ h₃ ha hinj
  change G ≤ 2*u/3+(13/21-(25/126)*u)*v+
    (1/3+starSurcharge ((max 3 two.card : ℕ):ℝ)-rankCredit (max 3 two.card)*u)*w-1/3-A-B+w^2 at H
  rw [ht,show max 3 4 = 4 by decide,rankCredit_values.2.2.1] at H
  norm_num [starSurcharge] at H
  have HV := mul_le_mul_of_nonneg_left hv (show 0 ≤ 13/21-(25/126)*u by linarith only [hu'])
  refine ⟨hu,hu',hw,hw',?_⟩
  change G ≤ LeanSuite.FKSFourLeaf.envelope u w-∑ e ∈ two, (y e)^2
  unfold LeanSuite.FKSFourLeaf.envelope
  nlinarith only [H,HV,hab.1,hB]


#print axioms gain_mixed_star_two_three
#print axioms gain_mixed_star_large_residual
#print axioms gain_mixed_star_q_residual
#print axioms gain_mixed_star_four_envelope
end
end FKS
