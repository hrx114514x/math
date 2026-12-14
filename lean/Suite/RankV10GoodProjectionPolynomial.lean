import Suite.RankV10PolynomialImageAvoidance
import Mathlib.Algebra.BigOperators.Field

open scoped BigOperators
namespace PPTRank
set_option maxHeartbeats 2400000

/-- If each forbidden vector-direction family has polynomial charts with
fewer affine parameters than quotient rows, a linear map can be chosen
whose kernel misses every nonzero vector in those charts. An arbitrary
additional nonvanishing polynomial condition on that map can be kept.
All charts and their parameter dimensions are explicit inputs. -/
theorem good_projection_polynomial_restricts_low_parameter_directions
    {J K L : Type} [Fintype J] [Fintype K] [Fintype L]
    (I : L → Type) [∀ l, Fintype (I l)]
    (p : ∀ l, K → MvPolynomial (I l) ℂ)
    (hd : ∀ l, Fintype.card (I l) < Fintype.card J)
     :
    ∃ G : MvPolynomial (J × K) ℂ, G ≠ 0 ∧ ∀ (Q : J × K → ℂ),
      MvPolynomial.eval Q G ≠ 0 → ∀ (l : L) (t : I l → ℂ),
      (fun k => MvPolynomial.eval t (p l k)) ≠ 0 →
        ∃ r : J, ∑ k, Q (r,k) * MvPolynomial.eval t (p l k) ≠ 0 := by
  classical
  let V (j : K) := {k : K // k ≠ j}
  let A (l : L × K) := I l.1 ⊕ (J × V l.2)
  let f (l : L × K) (i : J × K) : MvPolynomial (A l) ℂ :=
    if h : i.2 = l.2 then
      - ∑ k : V l.2, MvPolynomial.rename Sum.inl (p l.1 k.1) * MvPolynomial.X (Sum.inr (i.1,k))
    else MvPolynomial.rename Sum.inl (p l.1 l.2) * MvPolynomial.X (Sum.inr (i.1,⟨i.2,h⟩))
  letI (l : L × K) : Fintype (A l) := by dsimp only [A,V]; infer_instance
  have hA (l : L × K) : Fintype.card (A l) < Fintype.card (J × K) := by
    have hK : Fintype.card (V l.2) + 1 = Fintype.card K := by
      have hp : 0 < Fintype.card K := Fintype.card_pos_iff.mpr ⟨l.2⟩
      dsimp only [V]
      rw [Fintype.card_subtype_compl (fun k => k = l.2),Fintype.card_subtype_eq]
      omega
    change Fintype.card (I l.1 ⊕ (J × V l.2)) < Fintype.card (J × K)
    rw [Fintype.card_sum,Fintype.card_prod,Fintype.card_prod,← hK,Nat.mul_succ]
    have h := hd l.1
    omega
  choose q hq hvan using fun l => fewer_parameter_polynomial_image_has_equation (f l) (hA l)
  let G := ∏ l, q l
  have hG : G ≠ 0 := Finset.prod_ne_zero_iff.mpr fun l _ => hq l
  refine ⟨G,hG,fun Q hQ l t hnon => ?_⟩
  let v (k : K) := MvPolynomial.eval t (p l k)
  obtain ⟨j,hj⟩ : ∃ j, v j ≠ 0 := by
    apply Classical.byContradiction
    intro hh
    push_neg at hh
    exact hnon (funext hh)
  apply Classical.byContradiction
  intro hb
  push_neg at hb
  let args : A (l,j) → ℂ
    | Sum.inl i => t i
    | Sum.inr (r,k) => Q (r,k.1) / v j
  have hev (k : K) :
      MvPolynomial.eval args (MvPolynomial.rename (Sum.inl : I l → A (l,j)) (p l k)) = v k :=
    MvPolynomial.eval_rename (Sum.inl : I l → A (l,j)) args (p l k)
  have he : Q = fun i => MvPolynomial.eval args (f (l,j) i) := by
    funext i
    rcases i with ⟨r,k⟩
    by_cases hk : k = j
    · subst k
      have hs : (∑ k : V j, Q (r,k.1) * v k.1) + Q (r,j) * v j = 0 := by
        have hsum := Finset.sum_subtype (p := fun a : K => a ≠ j) (F := inferInstanceAs (Fintype (V j)))
          (Finset.univ.erase j) (fun a => by simp) (fun a => Q (r,a) * v a)
        rw [← hsum,Finset.sum_erase_add _ _ (Finset.mem_univ j)]
        exact hb r
      have hs' := eq_neg_of_add_eq_zero_left hs
      change Q (r,j) = MvPolynomial.eval args (f (l,j) (r,j))
      rw [show f (l,j) (r,j) =
        -∑ k : V j, MvPolynomial.rename Sum.inl (p l k.1) * MvPolynomial.X (Sum.inr (r,k)) by simp [f]]
      simp only [map_neg,map_sum,map_mul,hev,MvPolynomial.eval_X]
      change Q (r,j) = -(∑ k : V j, v k.1 * (Q (r,k.1) / v j))
      have hsum : (∑ k : V j, v k.1 * (Q (r,k.1) / v j)) =
          (∑ k : V j, Q (r,k.1) * v k.1) / v j := by
        rw [Finset.sum_div]
        apply Finset.sum_congr rfl
        intro k _
        ring
      rw [hsum,hs']
      field_simp
    · change Q (r,k) = MvPolynomial.eval args (f (l,j) (r,k))
      rw [show f (l,j) (r,k) =
        MvPolynomial.rename Sum.inl (p l j) * MvPolynomial.X (Sum.inr (r,⟨k,hk⟩)) by simp [f,hk]]
      simp only [map_mul,hev,MvPolynomial.eval_X]
      change Q (r,k) = v j * (Q (r,k) / v j)
      field_simp
  apply hQ
  change MvPolynomial.eval Q (∏ c, q c) = 0
  rw [map_prod]
  apply Finset.prod_eq_zero (Finset.mem_univ (l,j))
  rw [he]
  exact hvan (l,j) args

#print axioms good_projection_polynomial_restricts_low_parameter_directions
end PPTRank
