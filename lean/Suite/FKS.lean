import Mathlib.Tactic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Real.Basic

namespace FKS
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false

variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]

def rankFactor (k : ℕ) : ℝ := (k : ℝ) - 1 + 1 / (k : ℝ)
def discount (k : ℕ) : ℝ := 1 / rankFactor k

def Feasible (edges : E → Finset V) (x : E → ℝ) : Prop :=
  (∀ e, 0 ≤ x e) ∧ ∀ v, (∑ e ∈ Finset.univ.filter (fun e => v ∈ edges e), x e) ≤ 1

def Matching (edges : E → Finset V) (m : Finset E) : Prop :=
  ∀ e ∈ m, ∀ f ∈ m, e ≠ f → Disjoint (edges e) (edges f)

def Law (edges : E → Finset V) (p : Finset E → ℝ) : Prop :=
  (∀ m, 0 ≤ p m) ∧ (∑ m, p m) = 1 ∧ ∀ m, 0 < p m → Matching edges m

def marginal (p : Finset E → ℝ) (e : E) : ℝ := ∑ m, if e ∈ m then p m else 0

/-- fks.tex, Theorem 1: simultaneous exact marginals, with edge labels (so parallel
copies are allowed) and no uniformity or linearity assumption.  This definition is
the target statement, not a proof of it. -/
def GeneralFKS (V E : Type) [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E] : Prop :=
  ∀ edges : E → Finset V, (∀ e, (edges e).Nonempty) →
    ∀ x : E → ℝ, Feasible edges x →
    ∃ p : Finset E → ℝ, Law edges p ∧ ∀ e, marginal p e = discount (edges e).card * x e

theorem rankFactor_pos {k : ℕ} (hk : 1 ≤ k) : 0 < rankFactor k := by
  have h : (1 : ℝ) ≤ k := by exact_mod_cast hk
  unfold rankFactor
  have h' : 0 < (1 : ℝ) / k := by positivity
  linarith

theorem weighted_of_law (edges : E → Finset V) (he : ∀ e, (edges e).Nonempty)
    (x w : E → ℝ) (p : Finset E → ℝ) (hp : Law edges p)
    (hm : ∀ e, marginal p e = discount (edges e).card * x e) :
    ∃ m : Finset E, Matching edges m ∧ ∑ e, w e * x e ≤
      ∑ e ∈ m, rankFactor (edges e).card * w e := by
  let score (m : Finset E) := ∑ e ∈ m, rankFactor (edges e).card * w e
  have hexp : (∑ m, p m * score m) = ∑ e, w e * x e := by
    unfold score
    simp only [Finset.mul_sum]
    calc
      _ = ∑ m : Finset E, ∑ e : E, if e ∈ m then p m * (rankFactor (edges e).card * w e) else 0 := by
        apply Finset.sum_congr rfl
        intro m _
        rw [← Finset.sum_filter]
        simp
      _ = ∑ e : E, ∑ m : Finset E, if e ∈ m then p m * (rankFactor (edges e).card * w e) else 0 :=
        Finset.sum_comm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro e _
        have hr := (rankFactor_pos (Finset.card_pos.mpr (he e))).ne'
        have hs : (∑ m : Finset E, if e ∈ m then p m * (rankFactor (edges e).card * w e) else 0) =
            (marginal p e) * (rankFactor (edges e).card * w e) := by
          rw [marginal, Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro m _
          split <;> simp_all
        rw [hs, hm e, discount]
        field_simp
        ring
  classical
  by_contra! h
  let target := ∑ e, w e * x e
  have hnonempty : ∃ m : Finset E, 0 < p m := by
    by_contra! hz
    have hz' : ∀ m, p m = 0 := fun m => le_antisymm (hz m) (hp.1 m)
    have hp1 := hp.2.1
    simp [hz'] at hp1
  obtain ⟨m, hmpos⟩ := hnonempty
  have hh (m' : Finset E) (hm' : m' ∈ (Finset.univ : Finset (Finset E))) :
      p m' * score m' ≤ p m' * target := by
    by_cases hm0 : p m' = 0
    · simp [hm0]
    · have hpos : 0 < p m' := lt_of_le_of_ne (hp.1 m') (Ne.symm hm0)
      exact mul_le_mul_of_nonneg_left (h m' (hp.2.2 m' hpos)).le (hp.1 m')
  have hs := Finset.sum_lt_sum hh
    ⟨m, Finset.mem_univ _, mul_lt_mul_of_pos_left (h m (hp.2.2 m hmpos)) hmpos⟩
  rw [← Finset.sum_mul, hp.2.1, one_mul, hexp] at hs
  exact lt_irrefl _ hs

/-- The surplus of the scaled marginal vector in Section 2, as an exact finite identity. -/
theorem surplus_scaling (y : E → ℝ) (nb : E → Finset E) (α : ℝ) :
    (∑ e, (α * y e) * ((∑ f ∈ nb e, α * y f) - 1)) =
      α^2 * (∑ e, y e * ((∑ f ∈ nb e, y f) - 1)) -
        α * (1 - α) * ∑ e, y e := by
  simp_rw [← Finset.mul_sum]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro e _
  ring

/-- The final contradiction in the manuscript, with the two comparison hypotheses
kept explicit. This is not the general FKS theorem. -/
theorem critical_contradiction (α E0 Ez : ℝ) (ha : 0 < α) (ha1 : α < 1)
    (he : 0 < E0) (hg : 2 * α * E0 ≤ 2 * Ez) (hz : Ez < α^2 * E0) : False := by
  have hh := mul_pos (mul_pos ha (sub_pos.mpr ha1)) he
  nlinarith

/-- The concave scalar polynomial in the capped second-moment argument. -/
def capPolynomial (d t : ℝ) : ℝ := t * (1 + d - t) - d * (1 + d)

theorem capPolynomial_pos_between (d a b t : ℝ) (hat : a ≤ t) (htb : t ≤ b)
    (ha : 0 < capPolynomial d a) (hb : 0 < capPolynomial d b) : 0 < capPolynomial d t := by
  rcases lt_or_eq_of_le (hat.trans htb) with hab | hab
  · have hidentity :
      (b-a) * capPolynomial d t =
      (b-t) * capPolynomial d a + (t-a) * capPolynomial d b +
        (b-a) * ((t-a) * (b-t)) := by unfold capPolynomial; ring
    have hextra := mul_nonneg (sub_nonneg.mpr hab.le)
      (mul_nonneg (sub_nonneg.mpr hat) (sub_nonneg.mpr htb))
    have hp : 0 < (b-t) * capPolynomial d a + (t-a) * capPolynomial d b := by
      rcases lt_or_eq_of_le hat with ht | ht
      · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr htb) ha.le)
          (mul_pos (sub_pos.mpr ht) hb)
      · subst t
        simpa using mul_pos (sub_pos.mpr hab) ha
    exact (mul_pos_iff_of_pos_left (sub_pos.mpr hab)).mp
      (hidentity.symm ▸ add_pos_of_pos_of_nonneg hp hextra)
  · have ht : t = a := le_antisymm (htb.trans_eq hab.symm) hat
    simpa [ht] using ha

theorem capPolynomial_at_fraction (d k : ℝ) (hk : 3 ≤ k) (hd0 : 0 ≤ d)
    (hd : d < (k-1)/(k^2-k+1)) :
    0 < capPolynomial d ((1+d)/k) := by
  have hk0 : 0 < k := by linarith
  have hk2 : 0 < k^2 := by positivity
  have hkv : 0 < k^2-k+1 := by nlinarith [sq_nonneg (k-1)]
  have h0 := (lt_div_iff₀ hkv).mp hd
  have h1 : 0 < (1+d) * (k-1) - d*k^2 := by linarith
  have h2 : capPolynomial d ((1+d)/k) =
      (1+d) * ((1+d) * (k-1) - d*k^2) / k^2 := by
    unfold capPolynomial
    field_simp
    ring
  rw [h2]
  exact div_pos (mul_pos (by linarith) h1) hk2

theorem capPolynomial_at_three_quarters (d : ℝ) (hd0 : 0 ≤ d) (hd : d < 2/7) :
    0 < capPolynomial d (3/4) := by
  unfold capPolynomial
  nlinarith [mul_nonneg hd0 (sub_nonneg.mpr hd.le)]

theorem capPolynomial_at_six_sevenths (d : ℝ) (hd0 : 0 ≤ d) (hd : d < 1/8) :
    0 < capPolynomial d (6/7) := by
  unfold capPolynomial
  nlinarith [mul_nonneg hd0 (sub_nonneg.mpr hd.le)]

/-- Section 4, inactive-cap scalar step after the diagonal/first-variation
lemmas; this does not prove the PSD or optimization premises. -/
theorem no_inactive_cap (edge : Finset V) (p : V → ℝ) (d c : ℝ)
    (hk : 3 ≤ edge.card) (hd0 : 0 ≤ d)
    (hd : d < ((edge.card : ℝ)-1)/((edge.card : ℝ)^2-(edge.card : ℝ)+1))
    (hcap : ∀ v ∈ edge, p v ≤ c) (hdiag : ∀ v ∈ edge, capPolynomial d (p v) ≤ 0)
    (hvar : 1 + d ≤ ∑ v ∈ edge, p v) (hc : 0 < capPolynomial d c) : False := by
  let k : ℝ := edge.card
  have hkr : 3 ≤ k := by
    change 3 ≤ (edge.card : ℝ)
    exact_mod_cast hk
  have hk0 : 0 < k := by linarith
  have hthreshold := capPolynomial_at_fraction d k hkr hd0 hd
  have ht (v : V) (hv : v ∈ edge) : p v < (1+d)/k := by
    apply lt_of_not_ge
    intro h
    exact (not_lt_of_ge (hdiag v hv)) (capPolynomial_pos_between d _ c _ h (hcap v hv) hthreshold hc)
  have hn : edge.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨v, hv⟩ := hn
  have hs := Finset.sum_lt_sum (fun i hi => (ht i hi).le) ⟨v,hv,ht v hv⟩
  rw [Finset.sum_const, nsmul_eq_mul] at hs
  change (∑ v ∈ edge, p v) < k * ((1+d)/k) at hs
  have hprod : k * ((1+d)/k) = 1 + d := by field_simp
  exact (not_lt_of_ge hvar) (hprod ▸ hs)

/-- Closed overlap count, including self overlap and multiplicity by vertex. -/
def overlap (edges : E → Finset V) (e f : E) : ℝ := ((edges e ∩ edges f).card : ℝ)

theorem overlap_load_bound (edges : E → Finset V) (x : E → ℝ)
    (hx : Feasible edges x) (e : E) :
    (∑ f, overlap edges e f * x f) ≤ (edges e).card := by
  calc
    _ = ∑ f : E, ∑ v ∈ edges e, if v ∈ edges f then x f else 0 := by
      apply Finset.sum_congr rfl
      intro f _
      rw [← Finset.sum_filter]
      simp [overlap, Finset.filter_mem_eq_inter, nsmul_eq_mul]
    _ = ∑ v ∈ edges e, ∑ f ∈ Finset.univ.filter (fun f => v ∈ edges f), x f := by
      rw [Finset.sum_comm]
      simp_rw [Finset.sum_filter]
    _ ≤ ∑ v ∈ edges e, (1 : ℝ) := Finset.sum_le_sum (fun v _ => hx.2 v)
    _ = _ := by simp

def edgeMass (edges : E → Finset V) (x : E → ℝ) (e : E) : ℝ :=
  discount (edges e).card * x e

def meetingTerm (edges : E → Finset V) (x : E → ℝ) (e f : E) : ℝ :=
  if (edges e ∩ edges f).Nonempty then edgeMass edges x e * edgeMass edges x f else 0

def overlapTerm (edges : E → Finset V) (x : E → ℝ) (e f : E) : ℝ :=
  (discount (edges e).card * edgeMass edges x e) * (overlap edges e f * x f)

def budgetSurplus (edges : E → Finset V) (x : E → ℝ) : ℝ :=
  (∑ e, ∑ f, meetingTerm edges x e f) - ∑ e, edgeMass edges x e

/-- The manuscript's external surcharge, represented as an ordered pair sum
(the sum of the two orientations is the unordered-pair term). -/
def externalCost {C : Type} [DecidableEq C] (label : E → C)
    (edges : E → Finset V) (x : E → ℝ) : ℝ :=
  ∑ e, ∑ f, if label e = label f then 0 else
    overlapTerm edges x e f - meetingTerm edges x e f

/-- The aggregate clique cost, with the squared clique masses written as
within-part meeting pair sums. -/
def internalCost {C : Type} [DecidableEq C] (label : E → C)
    (edges : E → Finset V) (x : E → ℝ) : ℝ :=
  (∑ e, (((edges e).card : ℝ) * discount (edges e).card - 1) * edgeMass edges x e) +
    ∑ e, ∑ f, if label e = label f then
      meetingTerm edges x e f - overlapTerm edges x e f else 0

/-- Section 3's partition budget, before using intersecting parts to rewrite
the within-part meeting terms as squares. The bound applies to any labels. -/
theorem partition_budget {C : Type} [DecidableEq C] (label : E → C)
    (edges : E → Finset V) (x : E → ℝ) (he : ∀ e, (edges e).Nonempty)
    (hx : Feasible edges x) :
    budgetSurplus edges x + externalCost label edges x ≤ internalCost label edges x := by
  have hrow (e : E) : (∑ f, overlapTerm edges x e f) ≤
      ((edges e).card : ℝ) * discount (edges e).card * edgeMass edges x e := by
    have hp : 0 ≤ discount (edges e).card := div_nonneg (by norm_num)
      (rankFactor_pos (Finset.card_pos.mpr (he e))).le
    unfold overlapTerm
    rw [← Finset.mul_sum]
    have hh := mul_le_mul_of_nonneg_left (overlap_load_bound edges x hx e)
      (mul_nonneg hp (mul_nonneg hp (hx.1 e)))
    have hcomm : (discount (edges e).card * edgeMass edges x e) * ((edges e).card : ℝ) =
        ((edges e).card : ℝ) * discount (edges e).card * edgeMass edges x e := by ring
    exact hcomm ▸ hh
  have htotal := Finset.sum_le_sum (fun e (_ : e ∈ (Finset.univ : Finset E)) => hrow e)
  unfold budgetSurplus externalCost internalCost
  simp only [sub_mul, one_mul, Finset.sum_sub_distrib]
  have hsplit : (∑ e : E, ∑ f, overlapTerm edges x e f) +
      (∑ e : E, ∑ f, if label e = label f then meetingTerm edges x e f - overlapTerm edges x e f else 0) =
      (∑ e : E, ∑ f, meetingTerm edges x e f) +
      (∑ e : E, ∑ f, if label e = label f then 0 else overlapTerm edges x e f - meetingTerm edges x e f) := by
    calc
      _ = ∑ e : E, ∑ f : E, (overlapTerm edges x e f +
          if label e = label f then meetingTerm edges x e f - overlapTerm edges x e f else 0) := by
        simp only [Finset.sum_add_distrib]
      _ = ∑ e : E, ∑ f : E, (meetingTerm edges x e f +
          if label e = label f then 0 else overlapTerm edges x e f - meetingTerm edges x e f) := by
        apply Finset.sum_congr rfl
        intro e _
        apply Finset.sum_congr rfl
        intro f _
        by_cases h : label e = label f <;> simp [h]
      _ = _ := by simp only [Finset.sum_add_distrib]
  linarith

end
end FKS
