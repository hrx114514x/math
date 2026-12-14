import Suite.PrattV40QuantitativeRationalFrequency
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic

namespace QuantitativePratt
open scoped BigOperators
noncomputable section

@[ext] structure CompoundFrequencyIndex where
  p : ℕ
  q : ℕ
  a : ℕ
  b : ℕ
deriving DecidableEq

namespace CompoundFrequencyIndex

def swap (i : CompoundFrequencyIndex) : CompoundFrequencyIndex :=
  ⟨i.q,i.p,i.b,i.a⟩

def numerator (i : CompoundFrequencyIndex) : ℕ := i.a*i.q+i.b*i.p
def denominator (i : CompoundFrequencyIndex) : ℕ := i.p*i.q

def angle (i : CompoundFrequencyIndex) : ℝ := (i.numerator:ℝ)/i.denominator

def representative (i : CompoundFrequencyIndex) : ℝ := Int.fract i.angle

def Good (L : ℕ) (i : CompoundFrequencyIndex) : Prop :=
  i.p.Prime ∧ i.q.Prime ∧ i.p ≠ i.q ∧ 0 < i.a ∧ i.a < i.p ∧
    0 < i.b ∧ i.b < i.q ∧ i.p ≤ L ∧ i.q ≤ L

theorem angle_expansion (i : CompoundFrequencyIndex) (hp : 0 < i.p) (hq : 0 < i.q) :
    i.angle = (i.a:ℝ)/i.p + (i.b:ℝ)/i.q := by
  have hp' : (0:ℝ) < i.p := by exact_mod_cast hp
  have hq' : (0:ℝ) < i.q := by exact_mod_cast hq
  unfold angle numerator denominator
  push_cast
  field_simp <;> ring

theorem representative_range (i : CompoundFrequencyIndex) :
    0 ≤ i.representative ∧ i.representative < 1 :=
  ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩

theorem representative_spacing (L : ℕ) (hL : 0 < L) (i j : CompoundFrequencyIndex)
    (hi : i.Good L) (hj : j.Good L) (he : i.representative ≠ j.representative)
    (z : ℤ) : 1/(L:ℝ)^4 ≤ |i.representative-j.representative-z| := by
  obtain ⟨hpi,hqi,_,_,_,_,_,hip,hiq⟩ := hi
  obtain ⟨hpj,hqj,_,_,_,_,_,hjp,hjq⟩ := hj
  have s₁ : i.denominator ≤ L^2 := by
    rw [pow_two]
    exact Nat.mul_le_mul hip hiq
  have s₂ : j.denominator ≤ L^2 := by
    rw [pow_two]
    exact Nat.mul_le_mul hjp hjq
  apply normalized_rational_spacing i.representative j.representative
    (i.numerator:ℤ) (j.numerator:ℤ) ⌊i.angle⌋ ⌊j.angle⌋ i.denominator j.denominator
    (L:ℝ) (by exact_mod_cast hL) (Nat.mul_pos hpi.pos hqi.pos) (Nat.mul_pos hpj.pos hqj.pos)
    (by exact_mod_cast s₁) (by exact_mod_cast s₂)
      (representative_range i) (representative_range j) he _ _ z
  · rfl
  · rfl

theorem representative_eq_or_swap (L : ℕ) (i j : CompoundFrequencyIndex)
    (hi : i.Good L) (hj : j.Good L) (he : i.representative = j.representative) :
    i = j ∨ i = j.swap := by
  obtain ⟨hpi,hqi,hnei,hai,hap,hbi,hbq,_,_⟩ := hi
  obtain ⟨hpj,hqj,hnej,haj,har,hbj,hbs,_,_⟩ := hj
  have hd₁ : 0 < i.denominator := Nat.mul_pos hpi.pos hqi.pos
  have hd₂ : 0 < j.denominator := Nat.mul_pos hpj.pos hqj.pos
  have h := normalized_rational_eq_num_congruence i.numerator j.numerator i.denominator
      j.denominator ⌊i.angle⌋ ⌊j.angle⌋ hd₁ hd₂ he
  rcases two_prime_frequency_at_most_two i.p i.q j.p j.q i.a i.b j.a j.b
    hpi hqi hpj hqj hnei hnej ⟨hai,hap⟩ ⟨hbi,hbq⟩ ⟨haj,har⟩ ⟨hbj,hbs⟩ h with h | h
  · left
    cases i
    cases j
    simp_all [and_assoc]
  · right
    cases i
    cases j
    simp_all [swap,and_assoc]

theorem raw_card_le (L : ℕ) (F : Finset CompoundFrequencyIndex)
    (hf : ∀ i ∈ F, i.Good L) : F.card ≤ L^4 := by
  classical
  let f (i : F) : Fin L × Fin L × Fin L × Fin L :=
    (⟨i.val.p-1, by have ⟨hp,_,_,_,_,_,_,hLp,_⟩ := hf i.val i.property; have hh := hp.pos; omega⟩,
      ⟨i.val.q-1, by have ⟨_,hq,_,_,_,_,_,_,hLq⟩ := hf i.val i.property; have hh := hq.pos; omega⟩,
      ⟨i.val.a, by have ⟨_,_,_,_,ha,_,_,hLp,_⟩ := hf i.val i.property; exact ha.trans_le hLp⟩,
      ⟨i.val.b, by have ⟨_,_,_,_,_,_,hb,_,hLq⟩ := hf i.val i.property; exact hb.trans_le hLq⟩)
  have hi : Function.Injective f := by
    intro u v he
    have hu := hf u.val u.property
    have hv := hf v.val v.property
    have h1 := congrArg (fun x : Fin L × Fin L × Fin L × Fin L => x.1.val) he
    have h2 := congrArg (fun x : Fin L × Fin L × Fin L × Fin L => x.2.1.val) he
    have h3 := congrArg (fun x : Fin L × Fin L × Fin L × Fin L => x.2.2.1.val) he
    have h4 := congrArg (fun x : Fin L × Fin L × Fin L × Fin L => x.2.2.2.val) he
    change u.val.p-1 = v.val.p-1 at h1
    change u.val.q-1 = v.val.q-1 at h2
    change u.val.a = v.val.a at h3
    change u.val.b = v.val.b at h4
    have hu1 := hu.1.pos
    have hv1 := hv.1.pos
    have hu2 := hu.2.1.pos
    have hv2 := hv.2.1.pos
    have he₁ : u.val.p = v.val.p := by omega
    have he₂ : u.val.q = v.val.q := by omega
    apply Subtype.ext
    exact CompoundFrequencyIndex.ext he₁ he₂ h3 h4
  simpa [Fintype.card_prod, pow_succ, Nat.mul_assoc] using Fintype.card_le_of_injective f hi

theorem fiber_card_le_two (L : ℕ) (F : Finset CompoundFrequencyIndex)
    (hf : ∀ i ∈ F, i.Good L) (r : ℝ) :
    (F.filter (fun i => i.representative = r)).card ≤ 2 := by
  classical
  let B := F.filter (fun i => i.representative = r)
  by_cases h : B.Nonempty
  · obtain ⟨j,hj⟩ := h
    have hsub : B ⊆ {j,j.swap} := by
      intro i hi
      obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hi
      obtain ⟨h3, h4⟩ := Finset.mem_filter.mp hj
      have hh := representative_eq_or_swap L i j (hf i h1) (hf j h3) (h2.trans h4.symm)
      simpa using hh
    exact (Finset.card_le_card hsub).trans ((Finset.card_insert_le _ _).trans (by simp))
  · simp [Finset.not_nonempty_iff_eq_empty.mp h, B]
end CompoundFrequencyIndex

#print axioms CompoundFrequencyIndex.representative_spacing
#print axioms CompoundFrequencyIndex.representative_eq_or_swap
#print axioms CompoundFrequencyIndex.raw_card_le
#print axioms CompoundFrequencyIndex.fiber_card_le_two
end
end QuantitativePratt
