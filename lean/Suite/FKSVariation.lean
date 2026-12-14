import Suite.FKSGram

namespace FKS
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false

variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]

def Moments (edges : E → Finset V) (μ : E → ℝ) : ℝ :=
  ∑ v, (pointMass edges μ v)^2

def CappedLaw (edges : E → Finset V) (c : ℝ) (μ : E → ℝ) : Prop :=
  (∀ e, 0 ≤ μ e) ∧ (∑ e, μ e) = 1 ∧ (∀ v, pointMass edges μ v ≤ c)

def pushToward (μ : E → ℝ) (e : E) (t : ℝ) (f : E) : ℝ :=
  (1-t)*μ f + if f=e then t else 0

theorem exists_positive_uniform_lower {A : Type} [DecidableEq A] [Fintype A] (l : A → ℝ)
    (hl : ∀ a, 0 < l a) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ a, ε ≤ l a := by
  have h (s : Finset A) : ∃ ε : ℝ, 0 < ε ∧ ∀ a ∈ s, ε ≤ l a := by
    induction s using Finset.induction_on with
    | empty => exact ⟨1, by norm_num, by simp⟩
    | insert a s _ ih =>
      obtain ⟨b,hb,hs⟩ := ih
      refine ⟨min b (l a), lt_min hb (hl a), ?_⟩
      intro v hv
      rcases Finset.mem_insert.mp hv with rfl | hv
      · exact min_le_right _ _
      · exact (min_le_left _ _).trans (hs _ hv)
  obtain ⟨ε,hε,hs⟩ := h Finset.univ
  exact ⟨ε,hε, fun a => hs a (Finset.mem_univ _)⟩

theorem pushToward_point (edges : E → Finset V) (μ : E → ℝ) (e : E) (t : ℝ) (v : V) :
    pointMass edges (pushToward μ e t) v =
      pointMass edges μ v + t*(incidence edges v e - pointMass edges μ v) := by
  unfold pointMass pushToward
  simp only [mul_add, Finset.sum_add_distrib]
  have h₁ : (∑ x : E, incidence edges v x*((1-t)*μ x)) =
      (1-t) * ∑ x : E, incidence edges v x * μ x := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have h₂ : (∑ x : E, incidence edges v x * (if x=e then t else 0)) = t*incidence edges v e := by
    simp_rw [mul_ite, mul_zero]
    simp [mul_comm]
  rw [h₁,h₂]
  ring

theorem incidence_unit_interval (edges : E → Finset V) (e : E) (v : V) :
    0 ≤ incidence edges v e ∧ incidence edges v e ≤ 1 := by
  unfold incidence
  split <;> norm_num

theorem pushToward_capped (edges : E → Finset V) (μ : E → ℝ) (e : E) (t c : ℝ)
    (hμ : CappedLaw edges c μ) (ht : 0 ≤ t) (ht1 : t ≤ 1)
    (hslack : ∀ v, t ≤ c-pointMass edges μ v) :
    CappedLaw edges c (pushToward μ e t) := by
  constructor
  · intro f
    unfold pushToward
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr ht1) (hμ.1 f))
      (by split <;> simp [ht])
  · constructor
    · unfold pushToward
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, hμ.2.1]
      simp
    · intro v
      rw [pushToward_point]
      have hp : 0 ≤ pointMass edges μ v := Finset.sum_nonneg
        (fun f _ => mul_nonneg (incidence_unit_interval edges f v).1 (hμ.1 f))
      have hbound := mul_le_mul_of_nonneg_left
        (show incidence edges v e - pointMass edges μ v ≤ 1 by
          linarith [(incidence_unit_interval edges e v).2]) ht
      linarith [hslack v]

theorem real_quadratic_minimum_initial_slope (a b δ : ℝ) (hδ : 0 < δ) (hb : 0 ≤ b)
    (h : ∀ t, 0 ≤ t → t ≤ δ → 0 ≤ 2*t*a+t^2*b) : 0 ≤ a := by
  apply le_of_not_gt
  intro ha
  let t := min δ ((-a)/(1+b))
  have hden : 0 < 1+b := by linarith
  have ht : 0 < t := lt_min hδ (div_pos (neg_pos.mpr ha) hden)
  have htδ : t ≤ δ := min_le_left _ _
  have htb : t*(1+b) ≤ -a := (le_div_iff₀ hden).mp (min_le_right _ _)
  have hlin : 2*a+t*b < 0 := by linarith
  have hquad := mul_neg_of_pos_of_neg ht hlin
  have hh := h t ht.le htδ
  nlinarith only [hquad,hh]

def EdgeDot (edges : E → Finset V) (μ : E → ℝ) (e : E) : ℝ :=
  ∑ v, incidence edges v e * pointMass edges μ v

theorem moment_pushToward (edges : E → Finset V) (μ : E → ℝ) (e : E) (t : ℝ) :
    Moments edges (pushToward μ e t) =
    Moments edges μ + 2*t*(EdgeDot edges μ e - Moments edges μ) +
      t^2 * ∑ v, (incidence edges v e - pointMass edges μ v)^2 := by
  unfold Moments EdgeDot
  simp_rw [pushToward_point]
  have hsum : (∑ v, incidence edges v e * pointMass edges μ v) - (∑ v, (pointMass edges μ v)^2) =
      ∑ v, (incidence edges v e * pointMass edges μ v - (pointMass edges μ v)^2) := by
    simp only [Finset.sum_sub_distrib]
  rw [hsum, Finset.mul_sum, Finset.mul_sum]
  calc
    _ = ∑ v, ((pointMass edges μ v)^2 +
        (2*t)*(incidence edges v e * pointMass edges μ v - (pointMass edges μ v)^2) +
        t^2 * (incidence edges v e - pointMass edges μ v)^2) := by
      apply Finset.sum_congr rfl
      intro v _
      ring
    _ = _ := by simp only [Finset.sum_add_distrib]

theorem inactive_cap_first_variation (edges : E → Finset V) (μ : E → ℝ) (c : ℝ)
    (hμ : CappedLaw edges c μ) (hstrict : ∀ v, pointMass edges μ v < c)
    (hMin : ∀ μ', CappedLaw edges c μ' → Moments edges μ ≤ Moments edges μ') (e : E) :
    Moments edges μ ≤ EdgeDot edges μ e := by
  obtain ⟨ε,hε,hslack⟩ := exists_positive_uniform_lower
    (fun v => c-pointMass edges μ v) (fun v => sub_pos.mpr (hstrict v))
  have hrad : 0 < min ε 1 := lt_min hε (by norm_num)
  have hb : 0 ≤ ∑ v, (incidence edges v e-pointMass edges μ v)^2 :=
    Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hh := real_quadratic_minimum_initial_slope (EdgeDot edges μ e - Moments edges μ)
    _ _ hrad hb (by
      intro t ht htδ
      have h1 : t ≤ 1 := htδ.trans (min_le_right _ _)
      have h2 : t ≤ ε := htδ.trans (min_le_left _ _)
      have hin := pushToward_capped edges μ e t c hμ ht h1 (fun v => h2.trans (hslack v))
      have hp := hMin _ hin
      rw [moment_pushToward] at hp
      linarith only [hp])
  exact sub_nonneg.mp hh

theorem edgeDot_overlap (edges : E → Finset V) (μ : E → ℝ) (e : E) :
    EdgeDot edges μ e = ∑ f, overlap edges e f * μ f := by
  unfold EdgeDot pointMass
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [overlap_dot, Finset.sum_mul, mul_assoc]

theorem edgeDot_average (edges : E → Finset V) (μ : E → ℝ) :
    (∑ e, μ e * EdgeDot edges μ e) = Moments edges μ := by
  unfold EdgeDot Moments
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro v _
  rw [pow_two]
  conv_rhs => lhs; unfold pointMass
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro e _
  unfold pointMass
  ring

/-- At an inactive-cap minimizer all positive-support rows attain the same
overlap against the distribution. Zero-weight rows are not required to be equal. -/
theorem inactive_cap_stationary_support (edges : E → Finset V) (μ : E → ℝ) (c : ℝ)
    (hμ : CappedLaw edges c μ) (hstrict : ∀ v, pointMass edges μ v < c)
    (hMin : ∀ μ', CappedLaw edges c μ' → Moments edges μ ≤ Moments edges μ')
    (e : E) (he : 0 < μ e) :
    (∑ f, (overlap edges e f - 1) * μ f) = Moments edges μ-1 := by
  have hvar := inactive_cap_first_variation edges μ c hμ hstrict hMin
  have h0 (i : E) : 0 ≤ μ i * (EdgeDot edges μ i - Moments edges μ) :=
    mul_nonneg (hμ.1 i) (sub_nonneg.mpr (hvar i))
  have hSum : (∑ i, μ i * (EdgeDot edges μ i - Moments edges μ)) = 0 := by
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib, edgeDot_average, ← Finset.sum_mul, hμ.2.1, one_mul, sub_self]
  have hSingle := Finset.single_le_sum (fun i _ => h0 i) (Finset.mem_univ e)
  rw [hSum] at hSingle
  have hEq : EdgeDot edges μ e = Moments edges μ := by
    apply le_antisymm _ (hvar e)
    have hold := nonpos_of_mul_nonpos_right hSingle he
    exact sub_nonpos.mp hold
  rw [← hEq, edgeDot_overlap]
  simp_rw [sub_mul, one_mul]
  rw [Finset.sum_sub_distrib,hμ.2.1]

theorem edgeDot_sum_points (edges : E → Finset V) (μ : E → ℝ) (e : E) :
    EdgeDot edges μ e = ∑ v ∈ edges e, pointMass edges μ v := by
  unfold EdgeDot incidence
  have hset : Finset.univ.filter (fun v => v ∈ edges e) = edges e := by ext v; simp
  rw [← hset, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro v _
  by_cases h : v ∈ edges e <;> simp [h]

theorem moments_ge_one (edges : E → Finset V) (μ : E → ℝ)
    (hμ : ∀ e, 0 ≤ μ e) (hμ1 : (∑ e, μ e) = 1)
    (hclique : ∀ e f, (edges e ∩ edges f).Nonempty) : 1 ≤ Moments edges μ := by
  unfold Moments pointMass
  rw [gram_sum_of_squares]
  simp_rw [← overlap_dot]
  have hone : (∑ e, ∑ f, μ e * μ f) = 1 := by
    simp_rw [← Finset.mul_sum, hμ1, mul_one]
    exact hμ1
  rw [← hone]
  apply Finset.sum_le_sum
  intro e _
  apply Finset.sum_le_sum
  intro f _
  have ht : (1 : ℝ) ≤ overlap edges e f := by
    have hc : 1 ≤ (edges e ∩ edges f).card := Finset.card_pos.mpr (hclique e f)
    unfold overlap
    exact_mod_cast hc
  calc
    μ e * μ f = (1*μ e)*μ f := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ht (hμ e)) (hμ f)

/-- The inactive-minimizer branch of the (3/4) lemma in Section 4,
including establishment of the stationary equations by variation. -/
theorem inactive_cap_minimum_3_4 (edges : E → Finset V) (μ : E → ℝ) (e₀ : E)
    (hk : 3 ≤ (edges e₀).card) (hμ : CappedLaw edges (3/4) μ)
    (hstrict : ∀ v, pointMass edges μ v < 3/4)
    (hMin : ∀ μ', CappedLaw edges (3/4) μ' → Moments edges μ ≤ Moments edges μ')
    (hclique : ∀ e f, (edges e ∩ edges f).Nonempty) :
    ((edges e₀).card : ℝ)-1 ≤
      (Moments edges μ-1)*(((edges e₀).card : ℝ)^2-(edges e₀).card+1) := by
  have hd := sub_nonneg.mpr (moments_ge_one edges μ hμ.1 hμ.2.1 hclique)
  have hrow := inactive_cap_stationary_support edges μ _ hμ hstrict hMin
  have hw := inactive_cap_first_variation edges μ _ hμ hstrict hMin e₀
  rw [edgeDot_sum_points] at hw
  have hn : 1 + (Moments edges μ-1) ≤ ∑ v ∈ edges e₀, pointMass edges μ v := by linarith
  exact inactive_cap_three_quarters edges μ _ e₀ hk hμ.1 hμ.2.1 hd hclique hrow hμ.2.2 hn

end
end FKS
