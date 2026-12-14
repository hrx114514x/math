import Suite.RankV10CechLaurentToggleSign
namespace PPTRank
open scoped BigOperators

/-- Total differential of the two coordinate Čech grids. The global
parity convention uses the first intersection cardinality. -/
def productCechDifferential {I J R : Type*}
    [LinearOrder I] [LinearOrder J] [CommRing R]
    (c : Finset I→Finset J→R) (s : Finset I) (t : Finset J) : R :=
  cechIncidenceDifferential (fun a => c a t) s +
    (-1:R)^s.card * cechIncidenceDifferential (c s) t

/-- Toggle a first-factor coordinate in the total Čech grid. -/
def productCechFirstToggle {I J R : Type*}
    [LinearOrder I] [CommRing R]
    (k : I) (c : Finset I→Finset J→R) (s : Finset I) (t : Finset J) : R :=
  cechIncidenceToggle k (fun a => c a t) s

/-- Toggle a second-factor coordinate with the total-complex sign. -/
def productCechSecondToggle {I J R : Type*}
    [LinearOrder J] [CommRing R]
    (k : J) (c : Finset I→Finset J→R) (s : Finset I) (t : Finset J) : R :=
  (-1:R)^s.card * cechIncidenceToggle k (c s) t

private theorem projectiveSignSquare {R : Type*} [CommRing R] (n : ℕ) :
    (-1:R)^n * (-1:R)^n=1 := by rw [←mul_pow]; simp

private theorem localCechScale {I R : Type*} [LinearOrder I] [CommRing R]
    (z : R) (c : Finset I→R) (s : Finset I) :
    cechIncidenceDifferential (fun a => z*c a) s=z*cechIncidenceDifferential c s := by
  unfold cechIncidenceDifferential
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun _ _ => by ring)

private theorem localCechToggleScale {I R : Type*} [LinearOrder I] [CommRing R]
    (z : R) (k : I) (c : Finset I→R) (s : Finset I) :
    cechIncidenceToggle k (fun a => z*c a) s=z*cechIncidenceToggle k c s := by
  unfold cechIncidenceToggle
  split_ifs <;> ring

/-- The genuine total grid contracts along a first coordinate: the
opposite parity on the second differential cancels the mixed terms. -/
theorem product_cech_first_toggle_contracts_actual_total
    {I J R : Type*} [LinearOrder I] [LinearOrder J] [CommRing R]
    (k : I) (c : Finset I→Finset J→R) (s : Finset I) (t : Finset J) :
    productCechDifferential (productCechFirstToggle k c) s t +
      productCechFirstToggle k (productCechDifferential c) s t=c s t := by
  have H := cech_incidence_toggle_is_contracting_homotopy k (fun a => c a t) s
  by_cases hk : k∈s
  · unfold cechIncidenceToggle at H
    simpa only [productCechDifferential,productCechFirstToggle,cechIncidenceToggle,if_pos hk,
      cechIncidenceDifferential, mul_zero,add_zero,Finset.sum_const_zero] using H
  · have hRow : productCechFirstToggle k c s=
        fun u => (-1:R)^(cechPrecedingCount s k)*c (insert k s) u := by
      funext u
      simp only [productCechFirstToggle,cechIncidenceToggle,if_neg hk]
    have hSign : (-1:R)^(insert k s).card= -((-1:R)^s.card) := by
      rw [Finset.card_insert_of_not_mem hk,pow_succ,mul_neg_one]
    unfold productCechDifferential
    rw [hRow,localCechScale]
    change _ + (if k∈s then 0 else (-1:R)^(cechPrecedingCount s k) *
      (cechIncidenceDifferential (fun a => c a t) (insert k s) +
        (-1:R)^(insert k s).card * cechIncidenceDifferential (c (insert k s)) t)) = _
    rw [if_neg hk,hSign]
    unfold cechIncidenceToggle at H
    rw [if_neg hk] at H
    change cechIncidenceDifferential (fun a => cechIncidenceToggle k (fun b => c b t) a) s +
      (-1:R)^(cechPrecedingCount s k) * cechIncidenceDifferential (fun b => c b t) (insert k s) = _ at H
    rw [←H]
    simp only [productCechFirstToggle]
    ring

/-- The genuine total grid contracts along a second coordinate. -/
theorem product_cech_second_toggle_contracts_actual_total
    {I J R : Type*} [LinearOrder I] [LinearOrder J] [CommRing R]
    (k : J) (c : Finset I→Finset J→R) (s : Finset I) (t : Finset J) :
    productCechDifferential (productCechSecondToggle k c) s t +
      productCechSecondToggle k (productCechDifferential c) s t=c s t := by
  have H := cech_incidence_toggle_is_contracting_homotopy k (c s) t
  have hC (f g : Finset J→R) :
      cechIncidenceToggle k (fun u => f u+g u) t=
        cechIncidenceToggle k f t+cechIncidenceToggle k g t := by
    unfold cechIncidenceToggle
    split_ifs <;> ring
  have hF :
      cechIncidenceToggle k (fun u => cechIncidenceDifferential (fun a => c a u) s) t =
        ∑ i∈s,(-1:R)^(cechPrecedingCount s i) * cechIncidenceToggle k (c (s.erase i)) t := by
    by_cases hk : k∈t
    · simp [cechIncidenceToggle,hk]
    · simp only [cechIncidenceToggle,if_neg hk,cechIncidenceDifferential,Finset.mul_sum]
      exact Finset.sum_congr rfl (fun _ _ => by ring)
  have hMixed : cechIncidenceDifferential (fun a => productCechSecondToggle k c a t) s =
      -((-1:R)^s.card * cechIncidenceToggle k (fun u => cechIncidenceDifferential (fun a => c a u) s) t) := by
    rw [hF,Finset.mul_sum,←Finset.sum_neg_distrib]
    unfold cechIncidenceDifferential
    apply Finset.sum_congr rfl
    intro i hi
    have hcard := Finset.card_erase_add_one hi
    have hSign : (-1:R)^s.card= -((-1:R)^(s.erase i).card) := by
      rw [←hcard,pow_succ,mul_neg_one]
    rw [hSign]
    unfold productCechSecondToggle
    ring
  unfold productCechDifferential productCechSecondToggle
  have hda : cechIncidenceDifferential
      (fun a => (-1:R)^a.card * cechIncidenceToggle k (c a) t) s =
      -((-1:R)^s.card * cechIncidenceToggle k (fun u => cechIncidenceDifferential (fun a => c a u) s) t) := hMixed
  rw [hda,localCechScale,hC,localCechToggleScale,←H]
  have hsq := projectiveSignSquare (R:=R) s.card
  ring_nf at hsq ⊢
  rw [hsq]
  ring

#print axioms product_cech_first_toggle_contracts_actual_total
#print axioms product_cech_second_toggle_contracts_actual_total
end PPTRank
