import Suite.RankV10NeighborDirectionSaturation
namespace PPTRank
open scoped BigOperators
/-- The source improvement from k+1 to k+2 occupied directions is
strict: every occupied direction contains a positive weight, and every
neighbor contributes strictly below the norm-one value. -/
theorem strict_neighbor_angle_sum_has_at_least_two_extra_directions
    {G : Type*} [Fintype G] {J : G → Type*} [∀ i, Fintype (J i)]
    (k : ℕ) (m : ℝ) (hm0 : 0<m) (w a : ∀ g, J g → ℝ)
    (hw : ∀ g j, 0<w g j) (ha : ∀ g j, a g j<1)
    (hOcc : ∀ g, Nonempty (J g))
    (hm : ∀ g, (∑ j,w g j)≤m)
    (hT : (∑ g,∑ j,w g j*a g j)=((k+1:ℕ):ℝ)*m) :
    k+2≤Fintype.card G := by
  classical
  have hG : Nonempty G := by
    by_contra! he
    letI : IsEmpty G := not_nonempty_iff.mp he
    have Hk : (0:ℝ)<((k+1:ℕ):ℝ) := by exact_mod_cast Nat.zero_lt_succ k
    have H : 0<((k+1:ℕ):ℝ)*m := mul_pos Hk hm0
    have hz : ((k+1:ℕ):ℝ)*m=0 := by simpa using hT.symm
    exact ne_of_gt H hz
  have hLt (g : G) : (∑ j,w g j*a g j)<m := by
    letI : Nonempty (J g) := hOcc g
    apply lt_of_lt_of_le _ (hm g)
    apply Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
    intro j _
    exact (mul_lt_mul_of_pos_left (ha g j) (hw g j)).trans_eq (mul_one _)
  letI : Nonempty G := hG
  have H := Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty (α:=G)) (fun g _ => hLt g)
  rw [hT] at H
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at H
  have real := lt_of_mul_lt_mul_right H hm0.le
  have nat : k+1<Fintype.card G := by exact_mod_cast real
  omega
#print axioms strict_neighbor_angle_sum_has_at_least_two_extra_directions
end PPTRank
