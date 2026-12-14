import Suite.RankV10ActualCechKoszulTotal
namespace PPTRank
open scoped BigOperators

/-- Literal wedge-column filtration of the common Laurent total grid. -/
def vanishesBelowKoszulWedge {I J K R : Type*} [Zero R] (p : ℕ)
    (c : Finset K→Finset I→Finset J→R) : Prop :=
  ∀ k s t,k.card < p→c k s t=0

theorem segre_koszul_horizontal_vanishes_on_or_below_first_column
    {I J K R : Type*} [LinearOrder K] [CommRing R]
    (w : K→R) (c : Finset K→Finset I→Finset J→R) (p : ℕ)
    (hc : vanishesBelowKoszulWedge p c)
    (k : Finset K) (s : Finset I) (t : Finset J) (hp : k.card≤p) :
    segreKoszulHorizontal w c k s t=0 := by
  unfold segreKoszulHorizontal weightedKoszulDifferential
  apply Finset.sum_eq_zero
  intro i hi
  have h := Finset.card_erase_add_one hi
  have H : (k.erase i).card<p := by omega
  have hz := hc (k.erase i) s t H
  simpa only [hz,mul_zero]

theorem segre_koszul_vertical_vanishes_below_first_column
    {I J K R : Type*} [LinearOrder I] [LinearOrder J] [CommRing R]
    (c : Finset K→Finset I→Finset J→R) (p : ℕ)
    (hc : vanishesBelowKoszulWedge p c)
    (k : Finset K) (s : Finset I) (t : Finset J) (hp : k.card < p) :
    segreKoszulVertical c k s t=0 := by
  unfold segreKoszulVertical productCechDifferential cechIncidenceDifferential
  simp only [hc k _ _ hp,mul_zero,Finset.sum_const_zero,add_zero]

/-- Executable chain chase on the actual grid: lift a vertical primitive
from each wedge-p row, subtract that real total boundary, and thereby
delete an entire wedge column without changing the original total
boundary. The lift is explicitly supported in wedge column p. -/
theorem actual_total_koszul_remove_first_wedge_column
    {I J K R : Type*} [LinearOrder I] [LinearOrder J] [LinearOrder K]
    [CommRing R]
    (w : K→R) (b : Finset K→Finset I→Finset J→R)
    (p : ℕ) (hb : vanishesBelowKoszulWedge p b)
    (primitives : ∀ k,k.card=p→∃ a : Finset I→Finset J→R,
      ∀ s t,productCechDifferential a s t=b k s t) :
    ∃ a : Finset K→Finset I→Finset J→R,
      (∀ k s t,k.card≠p→a k s t=0) ∧
      vanishesBelowKoszulWedge (p+1) (fun k s t => b k s t-segreCechKoszulTotalDifferential w a k s t) ∧
      ∀ k s t,segreCechKoszulTotalDifferential w
        (fun k s t => b k s t-segreCechKoszulTotalDifferential w a k s t) k s t=
        segreCechKoszulTotalDifferential w b k s t := by
  classical
  let a : Finset K→Finset I→Finset J→R :=
    fun k => if h : k.card=p then Classical.choose (primitives k h) else 0
  have hA (k : Finset K) (s : Finset I) (t : Finset J) (h : k.card≠p) : a k s t=0 := by
    simp [a,h]
  have ha : vanishesBelowKoszulWedge p a := fun k s t h => hA k s t (ne_of_lt h)
  refine ⟨a,hA,?_,?_⟩
  · intro k s t hk
    unfold segreCechKoszulTotalDifferential
    dsimp only
    rw [segre_koszul_horizontal_vanishes_on_or_below_first_column w a p ha k s t (by omega),mul_zero,add_zero]
    by_cases h : k.card=p
    · change b k s t-productCechDifferential (a k) s t=0
      have h' : a k=Classical.choose (primitives k h) := dif_pos h
      rw [h',Classical.choose_spec (primitives k h) s t,sub_self]
    · have h' : k.card < p := by omega
      rw [hb k s t h',segre_koszul_vertical_vanishes_below_first_column a p ha k s t h',sub_zero]
  · intro k s t
    let u := segreCechKoszulTotalDifferential w a
    have hSub : segreCechKoszulTotalDifferential w (fun k s t => b k s t-u k s t) k s t =
        segreCechKoszulTotalDifferential w b k s t-segreCechKoszulTotalDifferential w u k s t := by
      unfold segreCechKoszulTotalDifferential segreKoszulVertical segreKoszulHorizontal
         productCechDifferential cechIncidenceDifferential weightedKoszulDifferential
      simp only [mul_sub,Finset.sum_sub_distrib]
      ring
    rw [hSub,actual_segre_cech_koszul_total_differential_square_zero w a k s t,sub_zero]

#print axioms actual_total_koszul_remove_first_wedge_column
end PPTRank
