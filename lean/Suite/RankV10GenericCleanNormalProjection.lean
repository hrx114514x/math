import Suite.RankV10ProjectionAvoidsPolynomialDirections
import Suite.RankV10DerivativeDirectionCharts

open scoped BigOperators
namespace PPTRank
set_option maxHeartbeats 2200000

/-- Generic linear projection preserves all nonzero directions of each
old clean normal family whose derivative image is a fixed linear part
plus a two-input bilinear part. The hypotheses are the chart dimensions
actually given in the manuscript. An additional nonvanishing polynomial
condition may be imposed on the projection. -/
theorem projection_preserves_clean_normal_families
    {J K L : Type} [Fintype J] [Fintype K] [Fintype L]
    (R U Y : L → Type) [∀ l, Fintype (R l)] [∀ l, Fintype (U l)] [∀ l, Fintype (Y l)]
    (lin : ∀ l, R l → K → ℂ) (bil : ∀ l, U l → Y l → K → ℂ)
    (dim : ∀ l, Fintype.card (R l) + Fintype.card (U l) + Fintype.card (Y l) ≤ Fintype.card J + 1)
    (G : MvPolynomial (J × K) ℂ) (hG : G ≠ 0) :
    ∃ Q : J × K → ℂ, MvPolynomial.eval Q G ≠ 0 ∧
      ∀ (l : L) (r : R l → ℂ) (u : U l → ℂ) (y : Y l → ℂ), y ≠ 0 →
        ∀ z : K → ℂ, z ≠ 0 →
          (∀ k, z k = (∑ a, r a * lin l a k) + (∑ a, ∑ b, u a * y b * bil l a b k)) →
            ∃ j : J, ∑ k, Q (j,k) * z k ≠ 0 := by
  classical
  let Ch := Σ l : L, (R l ⊕ U l) × Y l
  letI : Fintype Ch := inferInstanceAs (Fintype (Σ l : L, (R l ⊕ U l) × Y l))
  let P (c : Ch) :=
    {a : R c.1 ⊕ U c.1 // a ≠ c.2.1} ⊕ {b : Y c.1 // b ≠ c.2.2}
  letI (c : Ch) : Fintype (P c) := by dsimp only [P]; infer_instance
  let poly (c : Ch) (k : K) : MvPolynomial (P c) ℂ :=
    linearPlusBilinearChart (lin c.1) (bil c.1) c.2.1 c.2.2 k
  have hp (c : Ch) : Fintype.card (P c) < Fintype.card J := by
    have hR : 0 < Fintype.card (R c.1 ⊕ U c.1) := Fintype.card_pos_iff.mpr ⟨c.2.1⟩
    have hY : 0 < Fintype.card (Y c.1) := Fintype.card_pos_iff.mpr ⟨c.2.2⟩
    have hdim := dim c.1
    dsimp only [P]
    rw [Fintype.card_sum,Fintype.card_subtype_compl (fun i => i = c.2.1),
      Fintype.card_subtype_compl (fun i => i = c.2.2),Fintype.card_subtype_eq,
      Fintype.card_subtype_eq,Fintype.card_sum]
    rw [Fintype.card_sum] at hR
    omega
  obtain ⟨Q,hQ,hAvoid⟩ := linear_projection_avoids_low_parameter_polynomial_directions P poly hp G hG
  refine ⟨Q,hQ,fun l r u y hy z hz hexp => ?_⟩
  obtain ⟨i,j,c,t,hc,he⟩ := linear_plus_bilinear_directions_cover_by_polynomial_charts
    (lin l) (bil l) r u y hy z hz hexp
  let s : Ch := ⟨l,(i,j)⟩
  have hne : (fun k => MvPolynomial.eval t (poly s k)) ≠ 0 := by
    intro hh
    apply hz
    funext k
    have hk := congrFun hh k
    change MvPolynomial.eval t (linearPlusBilinearChart (lin l) (bil l) i j k) = 0 at hk
    rw [he k,hk,mul_zero]
    rfl
  obtain ⟨a,ha⟩ := hAvoid s t hne
  refine ⟨a,?_⟩
  have hsum : (∑ k, Q (a,k) * z k) = c * ∑ k, Q (a,k) * MvPolynomial.eval t (poly s k) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [he]
    change Q (a,k) * (c * MvPolynomial.eval t (poly s k)) =
      c * (Q (a,k) * MvPolynomial.eval t (poly s k))
    ring
  rw [hsum]
  exact mul_ne_zero hc ha

#print axioms projection_preserves_clean_normal_families
end PPTRank
