import Suite.FKS

namespace FKS
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 150000
set_option linter.unusedSectionVars false

variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]

/-- Weighted quadratic domination behind the manuscript's
`B ≼ d * diag(1/μ)` comparison, written without matrix inverses. -/
theorem weighted_symmetric_gram (B : E → E → ℝ) (μ t : E → ℝ) (d : ℝ)
    (hμ : ∀ e, 0 ≤ μ e) (hB : ∀ e f, 0 ≤ B e f)
    (hsym : ∀ e f, B e f = B f e)
    (hrow : ∀ e, 0 < μ e → (∑ f, B e f * μ f) = d) :
    (∑ e, ∑ f, B e f * μ e * μ f * (t e * t f)) ≤ d * (∑ e, μ e * (t e)^2) := by
  let left : ℝ := ∑ e, ∑ f, B e f * μ e * μ f * (t e * t f)
  let sums : ℝ := ∑ e, μ e * (t e)^2
  have harr (x y : ℝ) : 2 * (x*y) ≤ x^2 + y^2 := by nlinarith [sq_nonneg (x-y)]
  have h1 : (∑ e, ∑ f, B e f * μ e * μ f * (t e)^2) = d * sums := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro e _
    calc
      _ = (∑ f, B e f * μ f) * (μ e * (t e)^2) := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro f _
        ring
      _ = _ := by
        by_cases hz : μ e = 0
        · simp [hz]
        · rw [hrow e (lt_of_le_of_ne (hμ e) (Ne.symm hz))]
  have h2 : (∑ e, ∑ f, B e f * μ e * μ f * (t f)^2) = d * sums := by
    rw [Finset.sum_comm]
    calc
      _ = ∑ e, ∑ f, B e f * μ e * μ f * (t e)^2 := by
        apply Finset.sum_congr rfl
        intro e _
        apply Finset.sum_congr rfl
        intro f _
        rw [hsym f e]
        ring
      _ = _ := h1
  have hs : (∑ e, ∑ f, 2 * (B e f * μ e * μ f * (t e * t f))) ≤
      ∑ e, ∑ f, (B e f * μ e * μ f * (t e)^2 + B e f * μ e * μ f * (t f)^2) := by
    apply Finset.sum_le_sum
    intro e _
    apply Finset.sum_le_sum
    intro f _
    have h := mul_le_mul_of_nonneg_left (harr (t e) (t f))
      (mul_nonneg (mul_nonneg (hB e f) (hμ e)) (hμ f))
    linarith only [h]
  simp only [Finset.sum_add_distrib] at hs
  rw [h1,h2] at hs
  have h3 : 2 * left ≤ d * sums + d * sums := by
    simpa only [left, Finset.mul_sum] using hs
  linarith only [h3]

/-- Scalar endpoint of the diagonal argument: a squared coordinate bounded
by the rank-one test energy forces the asserted diagonal inequality. -/
theorem diagonal_from_test_energy (p d : ℝ) (_hp : 0 ≤ p) (hp1 : p ≤ 1) (hd : 0 ≤ d)
    (henergy : (p*(1-p/(1+d))) ^ 2 ≤ d * (p*(1-p/(1+d)))) :
    p*(1-p/(1+d)) ≤ d := by
  have hpos : 0 < 1 + d := by linarith
  have hfrac : p/(1+d) ≤ 1 := (div_le_iff₀ hpos).mpr (by linarith)
  by_contra! h
  exact (not_lt_of_ge henergy) (by
    have hh := mul_lt_mul_of_pos_right h (lt_of_le_of_lt hd h)
    simpa [pow_two] using hh)

def incidence (edges : E → Finset V) (v : V) (e : E) : ℝ :=
  if v ∈ edges e then 1 else 0

theorem overlap_dot (edges : E → Finset V) (e f : E) :
    overlap edges e f = ∑ v, incidence edges v e * incidence edges v f := by
  have hs : (∑ v ∈ (edges e ∩ edges f), (1 : ℝ)) = overlap edges e f := by
    simp [overlap]
  rw [← hs, ← Finset.univ_inter (edges e ∩ edges f), ← Finset.filter_mem_eq_inter,
    Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro v _
  by_cases he : v ∈ edges e <;> by_cases hf : v ∈ edges f <;> simp [incidence,he,hf]

/-- Expands the sum of squares of a finite matrix times a vector. -/
theorem gram_sum_of_squares (a : V → E → ℝ) (r : E → ℝ) :
    (∑ v, (∑ e, a v e * r e)^2) =
      ∑ e, ∑ f, (∑ v, a v e * a v f) * r e * r f := by
  calc
    _ = ∑ v, ∑ e, ∑ f, (a v e * r e) * (a v f * r f) := by
      apply Finset.sum_congr rfl
      intro v _
      rw [pow_two, Finset.sum_mul]
      simp_rw [Finset.mul_sum]
    _ = ∑ e, ∑ v, ∑ f, (a v e * r e) * (a v f * r f) := Finset.sum_comm
    _ = ∑ e, ∑ f, ∑ v, (a v e * r e) * (a v f * r f) := by
      apply Finset.sum_congr rfl
      intro e _
      rw [Finset.sum_comm]
    _ = _ := by
      simp_rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro e _
      apply Finset.sum_congr rfl
      intro f _
      apply Finset.sum_congr rfl
      intro v _
      ring

theorem stationary_overlap_gram (edges : E → Finset V) (μ t : E → ℝ) (d : ℝ)
    (hμ : ∀ e, 0 ≤ μ e)
    (hclique : ∀ e f, (edges e ∩ edges f).Nonempty)
    (hrow : ∀ e, 0 < μ e → (∑ f, (overlap edges e f - 1) * μ f) = d) :
    (∑ v, (∑ e, incidence edges v e * (μ e * t e))^2) ≤
      d * (∑ e, μ e * (t e)^2) + (∑ e, μ e * t e)^2 := by
  rw [gram_sum_of_squares]
  simp_rw [← overlap_dot]
  have hB (e f : E) : 0 ≤ overlap edges e f - 1 := by
    have hc : 1 ≤ (edges e ∩ edges f).card := Finset.card_pos.mpr (hclique e f)
    have h : (1 : ℝ) ≤ ((edges e ∩ edges f).card : ℝ) := by exact_mod_cast hc
    exact sub_nonneg.mpr h
  have hs (e f : E) : overlap edges e f - 1 = overlap edges f e - 1 := by
    simp [overlap, Finset.inter_comm]
  have hmain := weighted_symmetric_gram (fun e f => overlap edges e f - 1) μ t d hμ hB hs hrow
  have hdecomp : (∑ e, ∑ f, overlap edges e f * (μ e * t e) * (μ f * t f)) =
      (∑ e, ∑ f, (overlap edges e f - 1) * μ e * μ f * (t e * t f)) +
        (∑ e, μ e * t e)^2 := by
    have hsquare : (∑ e, μ e * t e)^2 = ∑ e, ∑ f, (μ e * t e) * (μ f * t f) := by
      rw [pow_two, Finset.sum_mul]
      simp only [Finset.mul_sum]
    rw [hsquare]
    calc
      _ = ∑ e, ∑ f,
          ((overlap edges e f - 1) * μ e * μ f * (t e * t f) + (μ e * t e) * (μ f * t f)) := by
        apply Finset.sum_congr rfl
        intro e _
        apply Finset.sum_congr rfl
        intro f _
        ring
      _ = _ := by simp only [Finset.sum_add_distrib]
  rw [hdecomp]
  exact add_le_add_right hmain _

def pointMass (edges : E → Finset V) (μ : E → ℝ) (v : V) : ℝ :=
  ∑ e, incidence edges v e * μ e

/-- The diagonal inequality (Section 4) from the stationary overlap
equations, proved directly with a rank-one test vector. -/
theorem stationary_diagonal (edges : E → Finset V) (μ : E → ℝ) (d : ℝ)
    (hμ : ∀ e, 0 ≤ μ e) (hμ1 : (∑ e, μ e) = 1) (hd : 0 ≤ d)
    (hclique : ∀ e f, (edges e ∩ edges f).Nonempty)
    (hrow : ∀ e, 0 < μ e → (∑ f, (overlap edges e f - 1) * μ f) = d) (v : V) :
    pointMass edges μ v * (1 - pointMass edges μ v / (1+d)) ≤ d := by
  let p := pointMass edges μ v
  let c := p/(1+d)
  let t (e : E) := incidence edges v e - c
  have hp0 : 0 ≤ p := Finset.sum_nonneg (by
    intro e _
    apply mul_nonneg _ (hμ e)
    simp [incidence]
    split <;> norm_num)
  have hp1 : p ≤ 1 := by
    rw [← hμ1]
    apply Finset.sum_le_sum
    intro e _
    by_cases h : v ∈ edges e <;> simp [incidence,h,hμ]
  have ht1 : (∑ e, μ e * t e) = p-c := by
    calc
      _ = ∑ e, (incidence edges v e * μ e - μ e * c) := by
        apply Finset.sum_congr rfl; intro e _; unfold t; ring
      _ = _ := by rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hμ1, one_mul]; rfl
  have ht2 : (∑ e, μ e * (t e)^2) = (1-2*c)*p+c^2 := by
    calc
      _ = ∑ e, ((1-2*c)*(incidence edges v e * μ e)+c^2*μ e) := by
        apply Finset.sum_congr rfl
        intro e _
        by_cases h : v ∈ edges e <;> simp [t,incidence,h] <;> ring
      _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hμ1, mul_one]; rfl
  have hcoord : (∑ e, incidence edges v e * (μ e * t e)) = p*(1-c) := by
    calc
      _ = ∑ e, (incidence edges v e * μ e)*(1-c) := by
        apply Finset.sum_congr rfl
        intro e _
        by_cases h : v ∈ edges e <;> simp [t,incidence,h]
      _ = _ := by rw [← Finset.sum_mul]; rfl
  have htotal := stationary_overlap_gram edges μ t d hμ hclique hrow
  have hone : (∑ e, incidence edges v e * (μ e * t e))^2 ≤
      ∑ u, (∑ e, incidence edges u e * (μ e * t e))^2 :=
    Finset.single_le_sum (fun u _ => sq_nonneg (∑ e, incidence edges u e * (μ e * t e))) (Finset.mem_univ v)
  have h := hone.trans htotal
  rw [hcoord,ht1,ht2] at h
  have htest : d*((1-2*c)*p+c^2) + (p-c)^2 = d*(p*(1-c)) := by
    have hden : 1+d ≠ 0 := by linarith
    unfold c
    field_simp
    ring
  rw [htest] at h
  exact diagonal_from_test_energy p d hp0 hp1 hd h

/-- The (3/4) inactive-cap case, assuming the first-variation equalities
on the support and inequality for the chosen minimum-cardinality edge. -/
theorem inactive_cap_three_quarters (edges : E → Finset V) (μ : E → ℝ) (d : ℝ) (e₀ : E)
    (hk : 3 ≤ (edges e₀).card)
    (hμ : ∀ e, 0 ≤ μ e) (hμ1 : (∑ e, μ e) = 1) (hd : 0 ≤ d)
    (hclique : ∀ e f, (edges e ∩ edges f).Nonempty)
    (hrow : ∀ e, 0 < μ e → (∑ f, (overlap edges e f - 1) * μ f) = d)
    (hcap : ∀ v, pointMass edges μ v ≤ 3/4)
    (hvar : 1 + d ≤ ∑ v ∈ edges e₀, pointMass edges μ v) :
    ((edges e₀).card : ℝ)-1 ≤ d*(((edges e₀).card : ℝ)^2-(edges e₀).card+1) := by
  let k : ℝ := (edges e₀).card
  have hk3 : 3 ≤ k := by change 3 ≤ ((edges e₀).card : ℝ); exact_mod_cast hk
  have hden : 0 < k^2-k+1 := by nlinarith [sq_nonneg (k-1)]
  have hA : (k-1)/(k^2-k+1) ≤ 2/7 := by
    apply (div_le_iff₀ hden).mpr
    nlinarith [mul_nonneg (show 0 ≤ k-3 by linarith) (show 0 ≤ 2*k-3 by linarith)]
  apply le_of_not_gt
  intro hlt
  change d*(k^2-k+1) < k-1 at hlt
  have hsmall := (lt_div_iff₀ hden).mpr hlt
  have hpoly := capPolynomial_at_three_quarters d hd (hsmall.trans_le hA)
  have hdet (v : V) : capPolynomial d (pointMass edges μ v) ≤ 0 := by
    let p := pointMass edges μ v
    have hd0 : 0 < 1+d := by linarith
    have hdiag := stationary_diagonal edges μ d hμ hμ1 hd hclique hrow v
    have hh := mul_le_mul_of_nonneg_right hdiag hd0.le
    have hmul : p * (1 - p/(1+d)) * (1+d) = p*(1+d-p) := by
      field_simp <;> ring
    change capPolynomial d p ≤ 0
    change p*(1-p/(1+d))*(1+d) ≤ d*(1+d) at hh
    rw [hmul] at hh
    exact sub_nonpos.mpr hh
  exact no_inactive_cap (edges e₀) (pointMass edges μ) d (3/4) hk hd hsmall
    (fun v _ => hcap v) (fun v _ => hdet v) hvar hpoly

end
end FKS
