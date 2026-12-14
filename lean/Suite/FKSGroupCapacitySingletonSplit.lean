import Suite.FKSGroupCapacityProjection

namespace FKS
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 0
set_option linter.unusedSectionVars false
variable {E : Type} [DecidableEq E] [Fintype E]

/-- Exact integral-cardinality threshold estimate used for allocating
singleton marginals between two possible free-capacity levels. -/
theorem singleton_positive_excess_budget (x : E → ℝ) (t : ℝ) (k : ℕ)
    (hx : ∀ e, 0 ≤ x e ∧ x e ≤ 1) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (h : (∑ e,x e) ≤ (k:ℝ)+t) :
    (∑ e,max 0 (x e-t)) ≤ (1-t)*(k:ℝ) := by
  classical
  let J := Finset.univ.filter (fun e => t < x e)
  have HJ : (∑ e,max 0 (x e-t)) = ∑ e ∈ J,(x e-t) := by
    unfold J
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro e _
    by_cases H : t < x e
    · rw [if_pos H,max_eq_right (sub_nonneg.mpr H.le)]
    · rw [if_neg H,max_eq_left (sub_nonpos.mpr (le_of_not_gt H))]
  rw [HJ]
  by_cases Hj : J.card≤k
  · have Hsum := Finset.sum_le_sum (s:=J)
      (fun e _ => sub_le_sub_right (hx e).2 t)
    simp only [Finset.sum_const,nsmul_eq_mul] at Hsum
    have HT : (J.card:ℝ) ≤ k := by exact_mod_cast Hj
    have H := mul_le_mul_of_nonneg_right HT (sub_nonneg.mpr ht')
    linarith only [H,Hsum]
  · have Hk : (k:ℝ)+1 ≤ J.card := by exact_mod_cast (show k+1≤J.card by omega)
    have HS := Finset.sum_le_sum_of_subset_of_nonneg (f:=x) (Finset.subset_univ J)
      (fun e _ _ => (hx e).1)
    have Hprod := mul_le_mul_of_nonneg_right Hk ht
    rw [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul]
    nlinarith only [Hprod,HS,h]

/-- For free capacity at least k always and at least k+1 in a state of
probability p, exact singleton masses can be split between the two states
without a max-flow oracle. The outputs are probability-weighted
coordinate masses, so this handles p=0 and p=1 as well. -/
theorem singleton_two_level_mass_split (x : E → ℝ) (p : ℝ) (k : ℕ)
    (hx : ∀ e, 0 ≤ x e ∧ x e ≤ 1) (hp : 0≤p) (hp' : p≤1)
    (ht : (∑ e,x e) ≤ (k:ℝ)+p) :
    ∃ a b : E → ℝ, (∀ e, 0≤a e ∧ a e≤1-p ∧ 0≤b e ∧ b e≤p ∧ a e+b e=x e) ∧
      (∑ e,a e) ≤ (1-p)*(k:ℝ) ∧ (∑ e,b e) ≤ p*((k:ℝ)+1) := by
  let lo (e : E) := max 0 (x e-p)
  let hi (e : E) := min (x e) (1-p)
  let z := ∑ e,x e
  let A := ∑ e,lo e
  let B := ∑ e,hi e
  let L := (1-p)*(k:ℝ)
  let U := p*((k:ℝ)+1)
  have hlo (e : E) : 0≤lo e ∧ x e-p≤lo e :=
    ⟨le_max_left _ _,le_max_right _ _⟩
  have hhi (e : E) : hi e≤x e ∧ hi e≤1-p :=
    ⟨min_le_left _ _,min_le_right _ _⟩
  have hLH (e : E) : lo e≤hi e := by
    unfold lo hi
    exact max_le (le_min (hx e).1 (sub_nonneg.mpr hp'))
      (le_min (by linarith only [hp]) (by linarith only [(hx e).2]))
  have HAB : A ≤ B := Finset.sum_le_sum (fun e _ => hLH e)
  have HAL : A ≤ L := singleton_positive_excess_budget x p k hx hp hp' ht
  have HB : z-U ≤ B := by
    have HT : z ≤ ((k+1:ℕ):ℝ)+(1-p) := by
      push_cast
      linarith only [ht,hp']
    have HG := singleton_positive_excess_budget x (1-p) (k+1) hx
      (sub_nonneg.mpr hp') (by linarith only [hp]) HT
    have HE (e : E) : x e - hi e = max 0 (x e-(1-p)) := by
      unfold hi
      by_cases H : x e≤1-p
      · rw [min_eq_left H,max_eq_left (sub_nonpos.mpr H)]
        ring
      · have H' := le_of_not_ge H
        rw [min_eq_right H',max_eq_right (sub_nonneg.mpr H')]
    have HZB : z-B = ∑ e,max 0 (x e-(1-p)) := by
      change (∑ e,x e)-(∑ e,hi e)=_
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl (fun e _ => HE e)
    rw [← HZB] at HG
    push_cast at HG
    dsimp only [U]
    linarith only [HG]
  have HL : z-U≤ L := by
    change z ≤ (k:ℝ)+p at ht
    dsimp only [L,U]
    linarith only [ht]
  let target := max A (z-U)
  have hta : A≤target := le_max_left _ _
  have htb : target≤B := max_le HAB HB
  have htl : target≤L := max_le HAL HL
  have htu : z-U≤target := le_max_right _ _
  let θ := if A=B then (0:ℝ) else (target-A)/(B-A)
  have hθ : 0≤θ ∧ θ≤1 := by
    unfold θ
    by_cases H : A=B
    · simp [H]
    · have HD := sub_pos.mpr (lt_of_le_of_ne HAB H)
      rw [if_neg H]
      exact ⟨div_nonneg (sub_nonneg.mpr hta) HD.le,
        (div_le_iff₀ HD).mpr (by linarith only [htb])⟩
  have hsum : A+θ*(B-A)=target := by
    unfold θ
    by_cases H : A=B
    · rw [if_pos H]
      linarith only [H,hta,htb]
    · have HD := sub_pos.mpr (lt_of_le_of_ne HAB H)
      rw [if_neg H,div_mul_cancel₀ _ HD.ne']
      ring
  let a (e : E) := lo e+θ*(hi e-lo e)
  let b (e : E) := x e-a e
  have hA (e : E) : lo e≤a e ∧ a e≤hi e := by
    have Hnon := sub_nonneg.mpr (hLH e)
    have H₁ := mul_nonneg hθ.1 Hnon
    have H₂ := mul_le_mul_of_nonneg_right hθ.2 Hnon
    unfold a
    constructor <;> linarith only [H₁,H₂]
  have hmass : (∑ e,a e)=target := by
    simp only [a,Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_sub_distrib]
    exact hsum
  refine ⟨a,b,?_,by rw [hmass]; exact htl,?_⟩
  · intro e
    have H := hA e
    obtain ⟨H₁,H₂⟩ := hlo e
    obtain ⟨H₃,H₄⟩ := hhi e
    dsimp only [b]
    constructor
    · linarith only [H.1,H₁]
    refine ⟨H.2.trans H₄,?_,?_,by ring⟩
    · linarith only [H.2,H₃]
    · linarith only [H.1,H₂]
  · simp only [b,Finset.sum_sub_distrib,hmass]
    change z-target≤U
    linarith only [htu]

#print axioms singleton_positive_excess_budget
#print axioms singleton_two_level_mass_split
end
end FKS
