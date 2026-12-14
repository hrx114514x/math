import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Order
import Mathlib.Tactic

namespace PPTRank
open scoped BigOperators

def cechPrecedingCount {I : Type*} [LinearOrder I] (s : Finset I) (i : I) : ℕ :=
  (s.filter fun j => j < i).card

private theorem cechPrecedingCount_erase {I : Type*} [LinearOrder I]
    (s : Finset I) {i k : I} (hi : i∈s) :
    cechPrecedingCount (s.erase i) k + (if i < k then 1 else 0) = cechPrecedingCount s k := by
  classical
  unfold cechPrecedingCount
  by_cases h : i < k
  · have he : (s.erase i).filter (fun j => j < k)=(s.filter (fun j => j < k)).erase i := by
      ext a
      simp only [Finset.mem_filter,Finset.mem_erase]
      tauto
    rw [he,if_pos h,Finset.card_erase_add_one (Finset.mem_filter.mpr ⟨hi,h⟩)]
  · have he : (s.erase i).filter (fun j => j < k)=s.filter (fun j => j < k) := by
      ext a
      simp only [Finset.mem_filter,Finset.mem_erase]
      constructor
      · rintro ⟨⟨_,ha⟩,h⟩
        exact ⟨ha,h⟩
      · rintro ⟨ha,h'⟩
        exact ⟨⟨fun e => h (e ▸ h'),ha⟩,h'⟩
    simp only [he,if_neg h,add_zero]

private theorem cechPrecedingCount_insert {I : Type*} [LinearOrder I]
    (s : Finset I) {i k : I} (hk : k∉s) :
    cechPrecedingCount (insert k s) i = cechPrecedingCount s i + (if k < i then 1 else 0) := by
  classical
  unfold cechPrecedingCount
  by_cases h : k < i
  · have he : (insert k s).filter (fun j => j < i)=insert k (s.filter (fun j => j < i)) := by
      ext a
      simp only [Finset.mem_filter,Finset.mem_insert]
      constructor
      · rintro ⟨e|ha,ha'⟩
        · exact Or.inl e
        · exact Or.inr ⟨ha,ha'⟩
      · rintro (rfl|⟨ha,ha'⟩)
        · exact ⟨Or.inl rfl,h⟩
        · exact ⟨Or.inr ha,ha'⟩
    rw [he,if_pos h,Finset.card_insert_of_not_mem]
    exact fun hm => hk (Finset.mem_filter.mp hm).1
  · have he : (insert k s).filter (fun j => j < i)=s.filter (fun j => j < i) := by
      ext a
      simp only [Finset.mem_filter,Finset.mem_insert]
      constructor
      · rintro ⟨rfl|ha,ha'⟩
        · exact False.elim (h ha')
        · exact ⟨ha,ha'⟩
      · exact fun hh => ⟨Or.inr hh.1,hh.2⟩
    simp only [he,if_neg h,add_zero]

/-- Arbitrary fixed coordinate ordering is allowed in the Čech toggle:
each off-diagonal pair has opposite incidence sign. -/
theorem cech_toggle_off_diagonal_exponent_differs_exactly_one
    {I : Type*} [LinearOrder I] (s : Finset I) {i k : I} (hi : i∈s) (hk : k∉s) :
    cechPrecedingCount s k + cechPrecedingCount (insert k s) i =
      cechPrecedingCount s i + cechPrecedingCount (s.erase i) k+1 := by
  have h₁ := cechPrecedingCount_erase s (k:=k) hi
  have h₂ := cechPrecedingCount_insert s (i:=i) hk
  have hne : i≠k := fun h => hk (h ▸ hi)
  rcases lt_or_gt_of_ne hne with h|h
  · rw [if_pos h] at h₁
    rw [if_neg (not_lt_of_ge h.le)] at h₂
    omega
  · rw [if_neg (not_lt_of_ge h.le)] at h₁
    rw [if_pos h] at h₂
    omega

/-- The ordinary augmented coordinate Čech incidence differential. -/
def cechIncidenceDifferential {I R : Type*} [LinearOrder I] [CommRing R]
    (c : Finset I→R) (s : Finset I) : R :=
  ∑ i∈s, (-1:R)^(cechPrecedingCount s i) * c (s.erase i)

/-- The signed coordinate toggle on augmented Čech cochains. -/
def cechIncidenceToggle {I R : Type*} [LinearOrder I] [CommRing R]
    (k : I) (c : Finset I→R) (s : Finset I) : R :=
  if k∈s then 0 else (-1:R)^(cechPrecedingCount s k) * c (insert k s)

private theorem negOnePow_square {R : Type*} [CommRing R] (n : ℕ) :
    (-1:R)^n * (-1:R)^n=1 := by
  rw [←mul_pow]
  simp

/-- Exact contracting-homotopy identity with the true incidence signs,
for one coordinate in the augmented Čech simplex. -/
theorem cech_incidence_toggle_is_contracting_homotopy
    {I R : Type*} [LinearOrder I] [CommRing R] (k : I)
    (c : Finset I→R) (s : Finset I) :
    cechIncidenceDifferential (cechIncidenceToggle k c) s +
      cechIncidenceToggle k (cechIncidenceDifferential c) s = c s := by
  classical
  by_cases hk : k∈s
  · unfold cechIncidenceDifferential cechIncidenceToggle
    rw [if_pos hk,add_zero,Finset.sum_eq_single_of_mem k hk]
    · have hmem : k∉s.erase k := Finset.not_mem_erase _ _
      have hcnt := cechPrecedingCount_erase s (k:=k) hk
      simp only [lt_irrefl,if_false,add_zero] at hcnt
      rw [if_neg hmem,hcnt,Finset.insert_erase hk,←mul_assoc,negOnePow_square,one_mul]
    · intro i hi hik
      rw [if_pos (Finset.mem_erase.mpr ⟨Ne.symm hik,hk⟩),mul_zero]
  · unfold cechIncidenceDifferential cechIncidenceToggle
    rw [if_neg hk]
    dsimp only
    rw [Finset.sum_insert hk,mul_add,Finset.erase_insert hk]
    have hcnt := cechPrecedingCount_insert s (i:=k) hk
    simp only [lt_irrefl,if_false,add_zero] at hcnt
    rw [hcnt,←mul_assoc,negOnePow_square,one_mul,Finset.mul_sum]
    have hOpp :
        (∑ i∈s,(-1:R)^(cechPrecedingCount s k) *
          ((-1:R)^(cechPrecedingCount (insert k s) i) * c ((insert k s).erase i))) =
        -(∑ i∈s,(-1:R)^(cechPrecedingCount s i) *
          (if k∈s.erase i then 0 else (-1:R)^(cechPrecedingCount (s.erase i) k) * c (insert k (s.erase i)))) := by
      rw [←Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro i hi
      have hik : i≠k := fun e => hk (e ▸ hi)
      have hks : k∉s.erase i := fun h => hk (Finset.mem_of_mem_erase h)
      rw [if_neg hks,Finset.erase_insert_of_ne (Ne.symm hik),←mul_assoc,←pow_add,
        cech_toggle_off_diagonal_exponent_differs_exactly_one s hi hk,pow_succ,mul_neg_one,neg_mul]
      simp only [pow_add,mul_assoc]
    rw [hOpp]
    abel

/-- For a fixed Laurent monomial, toggling an index outside its negative
support preserves its supported Čech subcomplex. -/
theorem cech_toggle_preserves_laurent_support
    {I R : Type*} [LinearOrder I] [CommRing R] (N : Finset I)
    (k : I) (hk : k∉N) (c : Finset I→R)
    (support : ∀ s,¬N⊆s→c s=0) :
    ∀ s,¬N⊆s→cechIncidenceToggle k c s=0 := by
  intro s hs
  unfold cechIncidenceToggle
  split_ifs with h
  · rfl
  · have H : ¬N⊆insert k s := by
      intro h'
      apply hs
      intro j hj
      rcases Finset.mem_insert.mp (h' hj) with he|hh
      · exact False.elim (hk (he ▸ hj))
      · exact hh
    rw [support _ H,mul_zero]

#print axioms cech_toggle_off_diagonal_exponent_differs_exactly_one
#print axioms cech_incidence_toggle_is_contracting_homotopy
#print axioms cech_toggle_preserves_laurent_support
end PPTRank
