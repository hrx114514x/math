import Suite.FKSGroupCapacitySingletonSplit
import Suite.FKSGroupCapacityUniformLaw

namespace FKS
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 0
set_option linter.unusedSectionVars false
variable {E : Type} [DecidableEq E] [Fintype E]

/-- From weighted coordinate masses satisfying the weighted box and
total-capacity conditions, produce a normalized bounded-subset law,
including the zero-probability state. -/
theorem weighted_bounded_subset_law (a : E→ℝ) (p : ℝ) (k : ℕ)
    (hp : 0≤p) (ha : ∀ e, 0≤a e ∧ a e≤p)
    (h : (∑ e,a e)≤p*(k:ℝ)) :
    ∃ q : Finset E → ℝ, BoundedSubsetLaw k q ∧ ∀ e,p*marginal q e=a e := by
  classical
  by_cases hp0 : p=0
  · let q (m : Finset E) : ℝ := if m=∅ then 1 else 0
    refine ⟨q,⟨?_,?_,?_⟩,?_⟩
    · intro e; by_cases H : e=∅ <;> simp [q,H]
    · simp [q]
    · intro m hm
      by_cases H : m=∅
      · simp [H]
      · simp [q,H] at hm
    · intro e
      have H : a e=0 := le_antisymm (hp0 ▸ (ha e).2) (ha e).1
      simp [hp0,H]
  · have hp' : 0<p := lt_of_le_of_ne hp (Ne.symm hp0)
    let w (e : E) := a e/p
    have hW (e : E) : 0≤w e ∧ w e≤1 := by
      exact ⟨div_nonneg (ha e).1 hp,(div_le_iff₀ hp').mpr (by simpa using (ha e).2)⟩
    have hsum : (∑ e,w e)≤(k:ℝ) := by
      simp only [w,← Finset.sum_div]
      apply (div_le_iff₀ hp').mpr
      simpa [mul_comm] using h
    obtain ⟨q,hq,hqm⟩ := uniform_capacity_marginal_law k w hW hsum
    refine ⟨q,hq,fun e => ?_⟩
    rw [hqm e]
    change p*(a e/p)=a e
    field_simp

/-- Two normalized conditional singleton distributions for the regular
capacity and the one-unit-larger free-capacity event. -/
theorem singleton_two_level_laws (x : E → ℝ) (p : ℝ) (k : ℕ)
    (hx : ∀ e, 0≤x e ∧ x e≤1) (hp : 0≤p) (hp' : p≤1)
    (ht : (∑ e,x e)≤(k:ℝ)+p) :
    ∃ qLo qHi : Finset E → ℝ,
      BoundedSubsetLaw k qLo ∧ BoundedSubsetLaw (k+1) qHi ∧
      ∀ e,(1-p)*marginal qLo e+p*marginal qHi e=x e := by
  obtain ⟨a,b,Hsplit,hA,hB⟩ := singleton_two_level_mass_split x p k hx hp hp' ht
  obtain ⟨qLo,hqLo,HL⟩ := weighted_bounded_subset_law a (1-p) k (sub_nonneg.mpr hp')
    (fun e => ⟨(Hsplit e).1,(Hsplit e).2.1⟩) hA
  obtain ⟨qHi,hqHi,HH⟩ := weighted_bounded_subset_law b p (k+1) hp
    (fun e => ⟨(Hsplit e).2.2.1,(Hsplit e).2.2.2.1⟩)
    (by push_cast; exact hB)
  exact ⟨qLo,qHi,hqLo,hqHi,fun e => by rw [HL e,HH e]; exact (Hsplit e).2.2.2.2⟩

/-- Couple singleton subsets to an already existing base law. The
construction preserves every base-state probability and exactly
realizes the requested singleton marginal. -/
theorem singleton_insert_along_flag {J : Type} [Fintype J]
    (w : J→ℝ) (hn : ∀ i, 0≤w i) (hwn : (∑ i,w i)=1)
    (high : J→Prop) [DecidablePred high]
    (cap : J→ℕ) (k : ℕ)
    (hlo : ∀ i, k≤cap i) (hhi : ∀ i, high i→k+1≤cap i)
    (x : E→ℝ) (hx : ∀ e, 0≤x e ∧ x e≤1)
    (hm : (∑ e,x e)≤(k:ℝ)+∑ i, if high i then w i else 0) :
    ∃ θ : J → Finset E → ℝ,
      (∀ i m, 0≤θ i m) ∧ (∀ i, (∑ m,θ i m)=w i) ∧
      (∀ i m, 0<θ i m→m.card≤cap i) ∧
      ∀ e, (∑ i, ∑ m, if e∈m then θ i m else 0)=x e := by
  classical
  let p := ∑ i,if high i then w i else 0
  have hp : 0≤p := Finset.sum_nonneg (fun i _ => by split <;> simp [hn])
  have hp' : p≤1 := by
    calc
      _ ≤ ∑ i,w i := Finset.sum_le_sum (fun i _ => by split <;> simp [hn])
      _ = 1 := hwn
  obtain ⟨lo,hi,hLo,hHi,hexact⟩ := singleton_two_level_laws x p k hx hp hp' hm
  let θ (i : J) (m : Finset E) := w i*(if high i then hi m else lo m)
  refine ⟨θ,?_,?_,?_,?_⟩
  · intro i m
    unfold θ
    exact mul_nonneg (hn i) (by by_cases H : high i <;> simp [H,hLo.1,hHi.1])
  · intro i
    by_cases H : high i
    · simp [θ,H,← Finset.mul_sum,hHi.2.1]
    · simp [θ,H,← Finset.mul_sum,hLo.2.1]
  · intro i m hm
    by_cases H : high i
    · have hm' : 0<hi m := by
        have J : 0<w i*hi m := by simpa [θ,H] using hm
        exact pos_of_mul_pos_right J (hn i)
      exact (hHi.2.2 _ hm').trans (hhi i H)
    · have hm' : 0<lo m := by
        have J : 0<w i*lo m := by simpa [θ,H] using hm
        exact pos_of_mul_pos_right J (hn i)
      exact (hLo.2.2 _ hm').trans (hlo i)
  · intro e
    have HI (i : J) :
        (∑ m, if e∈m then θ i m else 0) =
            (if high i then w i else 0)*marginal hi e +
            (if high i then 0 else w i)*marginal lo e := by
      unfold marginal
      by_cases H : high i <;> simp only [θ,H,if_true,if_false,zero_mul,zero_add,add_zero,Finset.mul_sum,Finset.sum_const_zero] <;>
        apply Finset.sum_congr rfl <;> intro m _ <;> split <;> simp_all
    have Hcompl : (∑ i, if high i then 0 else w i)=1-p := by
      have J : p+(∑ i, if high i then 0 else w i)=∑ i,w i := by
        rw [show p=(∑ i,if high i then w i else 0) from rfl,← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i _
        split <;> simp_all
      linarith only [J,hwn]
    simp_rw [HI,Finset.sum_add_distrib,← Finset.sum_mul]
    change p*marginal hi e+(∑ i,if high i then 0 else w i)*marginal lo e=x e
    rw [Hcompl,add_comm]
    exact hexact e

#print axioms singleton_two_level_laws
#print axioms singleton_insert_along_flag
end
end FKS
