import Suite.RankV10ActualTotalKoszulWedgeChase
import Suite.RankV10CoordinateKoszulLocalizesExact
namespace PPTRank
open scoped BigOperators

/-- Literal Čech-column filtration by the sum of coordinate
intersection cardinalities (offset by 2 for genuine affine charts). -/
def vanishesBelowTotalCechCard {I J K R : Type*} [Zero R] (p : ℕ)
    (c : Finset K→Finset I→Finset J→R) : Prop :=
  ∀ k s t,s.card+t.card < p→c k s t=0

theorem segre_koszul_vertical_vanishes_on_or_below_first_cech_card
    {I J K R : Type*} [LinearOrder I] [LinearOrder J] [CommRing R]
    (c : Finset K→Finset I→Finset J→R) (p : ℕ) (hc : vanishesBelowTotalCechCard p c)
    (k : Finset K) (s : Finset I) (t : Finset J) (hp : s.card+t.card≤p) :
    segreKoszulVertical c k s t=0 := by
  unfold segreKoszulVertical productCechDifferential cechIncidenceDifferential
  have H₁ : (∑ i∈s,(-1:R)^(cechPrecedingCount s i)*c k (s.erase i) t)=0 := by
    apply Finset.sum_eq_zero
    intro i hi
    have H := Finset.card_erase_add_one hi
    rw [hc k (s.erase i) t (by omega),mul_zero]
  have H₂ : (∑ i∈t,(-1:R)^(cechPrecedingCount t i)*c k s (t.erase i))=0 := by
    apply Finset.sum_eq_zero
    intro i hi
    have H := Finset.card_erase_add_one hi
    rw [hc k s (t.erase i) (by omega),mul_zero]
  simpa only [H₁,H₂,mul_zero,add_zero]

/-- Leading horizontal lift in the actual total grid. Multiplication
by ell followed by a true horizontal primitive on every leading
affine patch raises the Čech filtration, after subtracting one genuine
total boundary. At ell=1 this also removes an exact terminal row. -/
theorem actual_total_koszul_remove_first_cech_column
    {I J K R : Type*} [LinearOrder I] [LinearOrder J] [LinearOrder K]
    [CommRing R]
    (w : K→R) (b : Finset K→Finset I→Finset J→R) (ell : R)
    (p : ℕ) (hb : vanishesBelowTotalCechCard p b)
    (primitives : ∀ s t,s.card+t.card=p→∃ a : Finset K→R,
      ∀ k,weightedKoszulDifferential w a k=ell*b k s t) :
    ∃ a : Finset K→Finset I→Finset J→R,
      (∀ k s t,s.card+t.card≠p→a k s t=0) ∧
      vanishesBelowTotalCechCard (p+1)
        (fun k s t => ell*b k s t-segreCechKoszulTotalDifferential w a k s t) := by
  classical
  let sg (s : Finset I) (t : Finset J) : R := (-1:R)^(s.card+t.card)
  let a (k : Finset K) (s : Finset I) (t : Finset J) : R :=
    if h : s.card+t.card=p then sg s t*Classical.choose (primitives s t h) k else 0
  have hA (k : Finset K) (s : Finset I) (t : Finset J) (h : s.card+t.card≠p) : a k s t=0 := by
    simp [a,h]
  have ha : vanishesBelowTotalCechCard p a := fun k s t h => hA k s t (ne_of_lt h)
  refine ⟨a,hA,?_⟩
  intro k s t hk
  unfold segreCechKoszulTotalDifferential
  dsimp only
  rw [segre_koszul_vertical_vanishes_on_or_below_first_cech_card a p ha k s t (by omega),zero_add]
  by_cases h : s.card+t.card=p
  · have hAeq (u : Finset K) : a u s t=sg s t*Classical.choose (primitives s t h) u := dif_pos h
    unfold segreKoszulHorizontal
    simp_rw [hAeq]
    rw [weighted_koszul_differential_globally_scales,Classical.choose_spec (primitives s t h) k]
    change ell*b k s t-sg s t*(sg s t*(ell*b k s t))=0
    have hSg : sg s t*sg s t=1 := by
      dsimp [sg]
      rw [←mul_pow]
      simp
    rw [←mul_assoc,hSg,one_mul,sub_self]
  · have hl : s.card+t.card < p := by omega
    rw [hb k s t hl,mul_zero]
    unfold segreKoszulHorizontal weightedKoszulDifferential
    simp only [hA _ s t h,mul_zero,Finset.sum_const_zero,sub_zero]

#print axioms actual_total_koszul_remove_first_cech_column
end PPTRank
