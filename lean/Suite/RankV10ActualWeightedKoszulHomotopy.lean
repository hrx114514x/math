import Suite.RankV10CechLaurentToggleSign
namespace PPTRank
open scoped BigOperators

/-- Koszul differential in the cohomological signed-subset convention,
with its degrees shifted by the length of the list of generators. -/
def weightedKoszulDifferential {I R : Type*} [LinearOrder I] [CommRing R]
    (w : I→R) (c : Finset I→R) (s : Finset I) : R :=
  ∑ i∈s, (-1:R)^(cechPrecedingCount s i) * w i * c (s.erase i)

private theorem koszulNegOnePowSquare {R : Type*} [CommRing R] (n : ℕ) :
    (-1:R)^n * (-1:R)^n=1 := by rw [←mul_pow]; simp

private theorem weightedCechCountErase {I : Type*} [LinearOrder I]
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

private theorem weightedCechCountInsert {I : Type*} [LinearOrder I]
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

/-- Actual Koszul multiplication-by-one-generator homotopy in the finite
ordered subset model; the differential is the signed weighted addition of one index. -/
theorem weighted_koszul_generator_is_null_homotopic
    {I R : Type*} [LinearOrder I] [CommRing R] (k : I)
    (w : I→R) (c : Finset I→R) (s : Finset I) :
    weightedKoszulDifferential w (cechIncidenceToggle k c) s +
      cechIncidenceToggle k (weightedKoszulDifferential w c) s = w k*c s := by
  classical
  by_cases hk : k∈s
  · unfold weightedKoszulDifferential cechIncidenceToggle
    rw [if_pos hk,add_zero,Finset.sum_eq_single_of_mem k hk]
    · have hmem : k∉s.erase k := Finset.not_mem_erase _ _
      have hcnt := weightedCechCountErase s (k:=k) hk
      simp only [lt_irrefl,if_false,add_zero] at hcnt
      rw [if_neg hmem,hcnt,Finset.insert_erase hk,←mul_assoc]
      calc
        (-1:R)^(cechPrecedingCount s k) * w k * (-1:R)^(cechPrecedingCount s k) * c s =
            ((-1:R)^(cechPrecedingCount s k) * (-1:R)^(cechPrecedingCount s k)) * w k * c s := by ring
        _ = _ := by rw [koszulNegOnePowSquare,one_mul]
    · intro i hi hik
      rw [if_pos (Finset.mem_erase.mpr ⟨Ne.symm hik,hk⟩),mul_zero]
  · unfold weightedKoszulDifferential cechIncidenceToggle
    rw [if_neg hk]
    dsimp only
    rw [Finset.sum_insert hk,mul_add,Finset.erase_insert hk]
    have hcnt := weightedCechCountInsert s (i:=k) hk
    simp only [lt_irrefl,if_false,add_zero] at hcnt
    rw [hcnt,Finset.mul_sum]
    have hDiag : (-1:R)^(cechPrecedingCount s k) * ((-1:R)^(cechPrecedingCount s k) * w k * c s)=w k*c s := by
      rw [←mul_assoc,←mul_assoc,koszulNegOnePowSquare,one_mul]
    rw [hDiag]
    have hOpp :
        (∑ i∈s,(-1:R)^(cechPrecedingCount s k) *
          ((-1:R)^(cechPrecedingCount (insert k s) i) * w i * c ((insert k s).erase i))) =
        -(∑ i∈s,(-1:R)^(cechPrecedingCount s i) * w i *
          (if k∈s.erase i then 0 else (-1:R)^(cechPrecedingCount (s.erase i) k) * c (insert k (s.erase i)))) := by
      rw [←Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro i hi
      have hik : i≠k := fun e => hk (e ▸ hi)
      have hks : k∉s.erase i := fun h => hk (Finset.mem_of_mem_erase h)
      rw [if_neg hks,Finset.erase_insert_of_ne (Ne.symm hik)]
      have hsign : (-1:R)^(cechPrecedingCount s k) * (-1:R)^(cechPrecedingCount (insert k s) i) =
          -((-1:R)^(cechPrecedingCount s i) * (-1:R)^(cechPrecedingCount (s.erase i) k)) := by
        rw [←pow_add,cech_toggle_off_diagonal_exponent_differs_exactly_one s hi hk,pow_succ,mul_neg_one,pow_add]
      calc
        _ = ((-1:R)^(cechPrecedingCount s k) * (-1:R)^(cechPrecedingCount (insert k s) i)) * w i * c (insert k (s.erase i)) := by ring
        _ = _ := by rw [hsign]; ring
    rw [hOpp]
    abel


#print axioms weighted_koszul_generator_is_null_homotopic
end PPTRank
