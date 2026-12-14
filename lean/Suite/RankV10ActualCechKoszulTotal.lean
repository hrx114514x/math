import Suite.RankV10ProductCechMonomialContraction
import Suite.RankV10ActualWeightedKoszulSquareZeroAnyRing
namespace PPTRank
open scoped BigOperators

private theorem cechIncidence_add_aux {K R : Type*} [LinearOrder K] [CommRing R]
    (a b : Finset K→R) (u : Finset K) :
    cechIncidenceDifferential (fun v => a v+b v) u=
      cechIncidenceDifferential a u+cechIncidenceDifferential b u := by
  simp [cechIncidenceDifferential,mul_add,Finset.sum_add_distrib]

private theorem cechIncidence_scale_aux {K R : Type*} [LinearOrder K] [CommRing R]
    (a : Finset K→R) (r : R) (u : Finset K) :
    cechIncidenceDifferential (fun v => r*a v) u=r*cechIncidenceDifferential a u := by
  unfold cechIncidenceDifferential
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun _ _ => by ring)

private theorem cechIncidence_sq_aux {K R : Type*} [LinearOrder K] [CommRing R]
    (a : Finset K→R) (u : Finset K) :
    cechIncidenceDifferential (cechIncidenceDifferential a) u=0 := by
  have H : weightedKoszulDifferential (fun _ : K => (1:R))=cechIncidenceDifferential := by
    funext f q
    simp [weightedKoszulDifferential,cechIncidenceDifferential]
  rw [←H]
  exact actual_weighted_koszul_differential_square_zero_any_ring _ _ _

/-- The product Čech differential is an actual square-zero map on the
three-degree grid. -/
theorem actual_product_cech_differential_square_zero
    {I J R : Type*} [LinearOrder I] [LinearOrder J] [CommRing R]
    (c : Finset I→Finset J→R) (s : Finset I) (t : Finset J) :
    productCechDifferential (productCechDifferential c) s t=0 := by
  classical
  have hSwap :
      cechIncidenceDifferential (fun u => (-1:R)^u.card * cechIncidenceDifferential (c u) t) s =
        -((-1:R)^s.card * cechIncidenceDifferential
          (fun v => cechIncidenceDifferential (fun u => c u v) s) t) := by
    unfold cechIncidenceDifferential
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm (s:=t) (t:=s),←Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    rw [←Finset.sum_neg_distrib]
    have hSign : (-1:R)^s.card= -((-1:R)^(s.erase i).card) := by
      rw [←Finset.card_erase_add_one hi,pow_succ,mul_neg_one]
    rw [hSign]
    exact Finset.sum_congr rfl (fun _ _ => by ring)
  unfold productCechDifferential
  rw [cechIncidence_add_aux (fun a => cechIncidenceDifferential (fun z => c z t) a)
    (fun a => (-1:R)^a.card*cechIncidenceDifferential (c a) t) s]
  rw [cechIncidence_add_aux (fun t => cechIncidenceDifferential (fun a => c a t) s)
    (fun t => (-1:R)^s.card*cechIncidenceDifferential (c s) t) t]
  rw [cechIncidence_sq_aux,cechIncidence_scale_aux,cechIncidence_sq_aux,mul_zero,add_zero,zero_add,hSwap]
  ring

/-- Koszul differential is applied within each literal affine coordinate
intersection, where the defining equations are represented in the
common Laurent ring. -/
def segreKoszulHorizontal
    {I J K R : Type*} [LinearOrder K] [CommRing R]
    (w : K→R) (c : Finset K→Finset I→Finset J→R)
    (k : Finset K) (s : Finset I) (t : Finset J) : R :=
  weightedKoszulDifferential w (fun u => c u s t) k

def segreKoszulVertical
    {I J K R : Type*} [LinearOrder I] [LinearOrder J] [CommRing R]
    (c : Finset K→Finset I→Finset J→R)
    (k : Finset K) (s : Finset I) (t : Finset J) : R :=
  productCechDifferential (c k) s t

/-- Actual signed total differential for the common Laurent grid. -/
def segreCechKoszulTotalDifferential
    {I J K R : Type*} [LinearOrder I] [LinearOrder J] [LinearOrder K] [CommRing R]
    (w : K→R) (c : Finset K→Finset I→Finset J→R)
    (k : Finset K) (s : Finset I) (t : Finset J) : R :=
  segreKoszulVertical c k s t+(-1:R)^(s.card+t.card)*segreKoszulHorizontal w c k s t

/-- The unsigned actual Čech and Koszul row operators commute, because
polynomial coefficients restrict to the same Laurent entries. -/
theorem actual_segre_cech_koszul_unsigned_differentials_commute
    {I J K R : Type*} [LinearOrder I] [LinearOrder J] [LinearOrder K] [CommRing R]
    (w : K→R) (c : Finset K→Finset I→Finset J→R)
    (k : Finset K) (s : Finset I) (t : Finset J) :
    segreKoszulVertical (segreKoszulHorizontal w c) k s t=
      segreKoszulHorizontal w (segreKoszulVertical c) k s t := by
  unfold segreKoszulVertical segreKoszulHorizontal productCechDifferential
    weightedKoszulDifferential cechIncidenceDifferential
  simp only [mul_add,Finset.mul_sum,Finset.sum_add_distrib]
  congr 1
  · rw [Finset.sum_comm (s:=s) (t:=k)]
    exact Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => by ring))
  · rw [Finset.sum_comm (s:=t) (t:=k)]
    exact Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => by ring))

/-- The full common-Laurent Čech–Koszul grid really is a complex. -/
theorem actual_segre_cech_koszul_total_differential_square_zero
    {I J K R : Type*} [LinearOrder I] [LinearOrder J] [LinearOrder K]
    [CommRing R]
    (w : K→R) (c : Finset K→Finset I→Finset J→R)
    (k : Finset K) (s : Finset I) (t : Finset J) :
    segreCechKoszulTotalDifferential w (segreCechKoszulTotalDifferential w c) k s t=0 := by
  classical
  let sg (s : Finset I) (t : Finset J) := (-1:R)^(s.card+t.card)
  have hAddV (a b : Finset K→Finset I→Finset J→R) :
      segreKoszulVertical (fun x y z => a x y z+b x y z) k s t=
      segreKoszulVertical a k s t+segreKoszulVertical b k s t := by
    unfold segreKoszulVertical productCechDifferential cechIncidenceDifferential
    simp only [mul_add,Finset.sum_add_distrib]
    ring
  have hAddH (a b : Finset K→Finset I→Finset J→R) :
      segreKoszulHorizontal w (fun x y z => a x y z+b x y z) k s t=
      segreKoszulHorizontal w a k s t+segreKoszulHorizontal w b k s t := by
    simp only [segreKoszulHorizontal,weightedKoszulDifferential,mul_add,Finset.sum_add_distrib]
  have hScaleH (a : Finset K→Finset I→Finset J→R) :
      segreKoszulHorizontal w (fun x y z => sg y z*a x y z) k s t=
      sg s t*segreKoszulHorizontal w a k s t := by
    unfold segreKoszulHorizontal weightedKoszulDifferential
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun _ _ => by ring)
  have hScaleV (a : Finset K→Finset I→Finset J→R) :
      segreKoszulVertical (fun x y z => sg y z*a x y z) k s t=
      -(sg s t*segreKoszulVertical a k s t) := by
    unfold segreKoszulVertical productCechDifferential cechIncidenceDifferential
    simp only [mul_add,neg_add_rev]
    have h₁ : (∑ i∈s, (-1:R)^(cechPrecedingCount s i)*
        (sg (s.erase i) t*a k (s.erase i) t)) =
        -(sg s t*(∑ i∈s, (-1:R)^(cechPrecedingCount s i)*a k (s.erase i) t)) := by
      rw [Finset.mul_sum,←Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro i hi
      have hCard := Finset.card_erase_add_one hi
      have hSign : sg s t= -(sg (s.erase i) t) := by
        dsimp [sg]
        have h : s.card+t.card=(s.erase i).card+t.card+1 := by omega
        rw [h,pow_succ,mul_neg_one]
      rw [hSign]
      ring
    have h₂ : (∑ i∈t, (-1:R)^(cechPrecedingCount t i)*
        (sg s (t.erase i)*a k s (t.erase i))) =
        -(sg s t*(∑ i∈t, (-1:R)^(cechPrecedingCount t i)*a k s (t.erase i))) := by
      rw [Finset.mul_sum,←Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro i hi
      have hCard := Finset.card_erase_add_one hi
      have hSign : sg s t= -(sg s (t.erase i)) := by
        dsimp [sg]
        have h : s.card+t.card=s.card+(t.erase i).card+1 := by omega
        rw [h,pow_succ,mul_neg_one]
      rw [hSign]
      ring
    rw [h₁,h₂]
    ring
  have hv : segreKoszulVertical (segreKoszulVertical c) k s t=0 :=
    actual_product_cech_differential_square_zero (c k) s t
  have hh : segreKoszulHorizontal w (segreKoszulHorizontal w c) k s t=0 :=
    actual_weighted_koszul_differential_square_zero_any_ring w (fun k => c k s t) k
  change segreKoszulVertical (fun x y z => segreKoszulVertical c x y z+
      sg y z*segreKoszulHorizontal w c x y z) k s t+
    sg s t*segreKoszulHorizontal w (fun x y z => segreKoszulVertical c x y z+
      sg y z*segreKoszulHorizontal w c x y z) k s t=0
  rw [hAddV,hAddH,hScaleH,hScaleV,hv,hh,mul_zero,add_zero,zero_add,
    actual_segre_cech_koszul_unsigned_differentials_commute]
  ring

#print axioms actual_segre_cech_koszul_total_differential_square_zero

#print axioms actual_product_cech_differential_square_zero
#print axioms actual_segre_cech_koszul_unsigned_differentials_commute
end PPTRank
