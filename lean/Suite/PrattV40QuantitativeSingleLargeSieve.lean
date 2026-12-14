import Suite.PrattV40QuantitativeSieveScales
import Suite.PrattV40QuantitativeRationalFrequency

namespace QuantitativePratt
open scoped BigOperators
noncomputable section

@[ext] structure SingleFrequencyIndex where
  p : ℕ
  a : ℕ
deriving DecidableEq
namespace SingleFrequencyIndex

def angle (i : SingleFrequencyIndex) : ℝ := (i.a:ℝ)/i.p
def Good (L : ℕ) (i : SingleFrequencyIndex) : Prop :=
  i.p.Prime ∧ 0 < i.a ∧ i.a < i.p ∧ i.p ≤ L

theorem angle_range (L : ℕ) (i : SingleFrequencyIndex) (h : i.Good L) :
    0 ≤ i.angle ∧ i.angle < 1 := by
  unfold angle
  obtain ⟨hp,ha,hap,_⟩ := h
  have hp' : (0:ℝ) < i.p := by exact_mod_cast hp.pos
  exact ⟨by positivity, (div_lt_one hp').2 (by exact_mod_cast hap)⟩

theorem angle_injective (L : ℕ) (i j : SingleFrequencyIndex)
    (hi : i.Good L) (hj : j.Good L) (h : i.angle = j.angle) : i = j := by
  obtain ⟨hi,ha,hap,_⟩ := hi
  obtain ⟨hj,hb,hbq,_⟩ := hj
  have hC := normalized_rational_eq_num_congruence i.a j.a i.p j.p 0 0 hi.pos hj.pos
    (by simpa only [Int.cast_zero, sub_zero] using h)
  have hp := (hi.coprime_iff_not_dvd).2 (fun hh => (not_le_of_gt hap) (Nat.le_of_dvd ha hh))
  have hq := (hj.coprime_iff_not_dvd).2 (fun hh => (not_le_of_gt hbq) (Nat.le_of_dvd hb hh))
  have he := primitive_grid_denominator_unique i.a j.a i.p j.p hp hq hC
  rw [← he] at hC
  have hmod : i.a ≡ j.a [MOD i.p] := hC.mul_right_cancel' hi.ne_zero
  have he' : i.a = j.a := by
    rw [← he] at hbq
    simpa only [Nat.ModEq,Nat.mod_eq_of_lt hap,Nat.mod_eq_of_lt hbq] using hmod
  exact SingleFrequencyIndex.ext he he'

theorem raw_card_le (L : ℕ) (F : Finset SingleFrequencyIndex)
    (hf : ∀ i ∈ F, i.Good L) : F.card ≤ L^2 := by
  classical
  let f (i : F) : Fin L × Fin L :=
    (⟨i.val.p-1, by have ⟨hp,_,_,hL⟩ := hf i.val i.property; have hh := hp.pos; omega⟩,
      ⟨i.val.a, by have ⟨_,_,ha,hL⟩ := hf i.val i.property; exact ha.trans_le hL⟩)
  have hi : Function.Injective f := by
    intro u v he
    have hu := (hf u.val u.property).1.pos
    have hv := (hf v.val v.property).1.pos
    have h1 := congrArg (fun x : Fin L × Fin L => x.1.val) he
    have h2 := congrArg (fun x : Fin L × Fin L => x.2.val) he
    change u.val.p-1 = v.val.p-1 at h1
    change u.val.a = v.val.a at h2
    have he₁ : u.val.p = v.val.p := by omega
    apply Subtype.ext
    exact SingleFrequencyIndex.ext he₁ h2
  simpa [Fintype.card_prod, pow_two] using Fintype.card_le_of_injective f hi

end SingleFrequencyIndex

/-- Exact single prime source frequencies, with no external large-sieve
hypothesis and no replacement of the primitive frequencies. -/
theorem single_frequency_large_sieve (F : Finset SingleFrequencyIndex)
    (L M : ℕ) (hL : 0 < L) (hM : 2*(L:ℝ)^6 ≤ M)
    (hF : ∀ i ∈ F, i.Good L) (f : ℕ → ℂ) :
    (∑ i ∈ F, ‖∑ j ∈ Finset.range M, f j * circlePhase i.angle^j‖^2) ≤
      2*(M:ℝ) * ∑ j ∈ Finset.range M, ‖f j‖^2 := by
  have hL' : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hL2 : (L:ℝ) ≤ (L:ℝ)^2 := by
    have H : (L:ℝ)^1 ≤ (L:ℝ)^2 := pow_le_pow_right₀ hL' (show (1:ℕ) ≤ 2 by decide)
    simpa only [pow_one] using H
  apply elementary_circle_large_sieve_at_scale F SingleFrequencyIndex.angle M L hL' _ hM
    (fun i hi => i.angle_range L (hF i hi)) _ f
  · have h := SingleFrequencyIndex.raw_card_le L F hF
    have h' : (F.card:ℝ) ≤ (L:ℝ)^2 := by exact_mod_cast h
    exact h'.trans (pow_le_pow_right₀ hL' (show 2 ≤ 4 by decide))
  · intro i hi j hj hij z
    obtain ⟨hpi,_,_,hLi⟩ := hF i hi
    obtain ⟨hpj,_,_,hLj⟩ := hF j hj
    have hLi' : (i.p:ℝ) ≤ L := by exact_mod_cast hLi
    have hLj' : (j.p:ℝ) ≤ L := by exact_mod_cast hLj
    apply normalized_rational_spacing i.angle j.angle i.a j.a 0 0 i.p j.p (L:ℝ)
      (by positivity) hpi.pos hpj.pos (hLi'.trans hL2) (hLj'.trans hL2)
      (i.angle_range L (hF i hi)) (j.angle_range L (hF j hj))
      (fun h => hij (i.angle_injective L j (hF i hi) (hF j hj) h)) _ _ z
    · simp [SingleFrequencyIndex.angle]
    · simp [SingleFrequencyIndex.angle]

#print axioms SingleFrequencyIndex.angle_injective
#print axioms SingleFrequencyIndex.raw_card_le
#print axioms single_frequency_large_sieve
end
end QuantitativePratt
