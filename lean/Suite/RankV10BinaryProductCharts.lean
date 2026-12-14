import Suite.RankV10GoodProjectionPolynomial
import Suite.RankV10DerivativeDirectionCharts

open scoped BigOperators
namespace PPTRank
set_option maxHeartbeats 1800000

abbrev BinaryProductChartIndex (n : ℕ) := ((Fin 0 ⊕ Fin 2) × Fin n)
abbrev BinaryProductChartVariables {n : ℕ} (c : BinaryProductChartIndex n) :=
  {a : Fin 0 ⊕ Fin 2 // a ≠ c.1} ⊕ {b : Fin n // b ≠ c.2}

noncomputable def binaryProductChart {K : Type} {n : ℕ} (bil : Fin 2 → Fin n → K → ℂ)
    (c : BinaryProductChartIndex n) (k : K) :
    MvPolynomial (BinaryProductChartVariables c) ℂ :=
  linearPlusBilinearChart (fun _ : Fin 0 => fun _ : K => (0 : ℂ)) bil c.1 c.2 k

theorem binary_product_chart_card {n : ℕ} (c : BinaryProductChartIndex n) :
    Fintype.card (BinaryProductChartVariables c) = n := by
  have hn : 0 < n := by have h := (c.2).isLt; omega
  rw [Fintype.card_sum,Fintype.card_subtype_compl (fun i => i = c.1),
    Fintype.card_subtype_compl (fun i => i = c.2),Fintype.card_subtype_eq,
    Fintype.card_subtype_eq,Fintype.card_sum]
  simp
  omega

private theorem binary_product_charts_cover {K : Type} [Fintype K] {n : ℕ}
    (bil : Fin 2 → Fin n → K → ℂ) (u : Fin 2 → ℂ) (y : Fin n → ℂ)
    (z : K → ℂ) (hz : z ≠ 0)
    (he : ∀ k, z k = ∑ i, ∑ j, u i * y j * bil i j k) :
    ∃ (c : BinaryProductChartIndex n) (a : ℂ) (t : BinaryProductChartVariables c → ℂ),
      a ≠ 0 ∧ ∀ k, z k = a * MvPolynomial.eval t (binaryProductChart bil c k) := by
  have hy : y ≠ 0 := by
    intro h
    apply hz
    ext k
    simp [he,h]
  obtain ⟨i,j,a,t,ha,ht⟩ := linear_plus_bilinear_directions_cover_by_polynomial_charts
    (fun _ : Fin 0 => fun _ : K => (0 : ℂ)) bil 0 u y hy z hz (by simpa using he)
  exact ⟨(i,j),a,t,ha,ht⟩

/-- An affine cone over a bilinear product on a two-dimensional source
has charts with only n+1 parameters (including scale). -/
theorem binary_product_affine_charts_cover {K : Type} [Fintype K] {n : ℕ}
    (bil : Fin 2 → Fin n → K → ℂ) (u : Fin 2 → ℂ) (y : Fin n → ℂ)
    (z : K → ℂ) (hz : z ≠ 0)
    (he : ∀ k, z k = ∑ i, ∑ j, u i * y j * bil i j k) :
    ∃ (c : BinaryProductChartIndex n) (t : Unit ⊕ BinaryProductChartVariables c → ℂ),
      z = fun k => MvPolynomial.eval t (MvPolynomial.X (Sum.inl ()) *
        MvPolynomial.rename Sum.inr (binaryProductChart bil c k)) := by
  obtain ⟨c,a,t,_,ht⟩ := binary_product_charts_cover bil u y z hz he
  refine ⟨c,Sum.elim (fun _ => a) t,funext fun k => ?_⟩
  simp [ht, MvPolynomial.eval_rename,Function.comp_def]

/-- A genuine polynomial open condition on projection entries keeps the
whole nonzero binary-product cone from meeting the projection kernel. -/
theorem polynomial_open_projection_preserves_binary_products
    {K : Type} [Fintype K] {n : ℕ} (bil : Fin 2 → Fin n → K → ℂ) :
    ∃ G : MvPolynomial (Fin (n+1) × K) ℂ, G ≠ 0 ∧
      ∀ Q : Fin (n+1) × K → ℂ, MvPolynomial.eval Q G ≠ 0 →
      ∀ (u : Fin 2 → ℂ) (y : Fin n → ℂ) (z : K → ℂ), z ≠ 0 →
      (∀ k, z k = ∑ i, ∑ j, u i * y j * bil i j k) →
      ∃ r, ∑ k, Q (r,k) * z k ≠ 0 := by
  classical
  obtain ⟨G,hG,hgood⟩ := good_projection_polynomial_restricts_low_parameter_directions
    (J := Fin (n+1)) BinaryProductChartVariables (binaryProductChart bil)
    (fun c => by change Fintype.card (BinaryProductChartVariables c) < Fintype.card (Fin (n+1)); rw [binary_product_chart_card,Fintype.card_fin]; omega)
  refine ⟨G,hG,fun Q hQ u y z hz he => ?_⟩
  obtain ⟨c,a,t,ha,ht⟩ := binary_product_charts_cover bil u y z hz he
  have hv : (fun k => MvPolynomial.eval t (binaryProductChart bil c k)) ≠ 0 := by
    intro h
    apply hz
    ext k
    simp [ht,congrFun h k]
  obtain ⟨r,hr⟩ := hgood Q hQ c t hv
  refine ⟨r,?_⟩
  have hsum : (∑ k, Q (r,k) * z k) =
      a * ∑ k, Q (r,k) * MvPolynomial.eval t (binaryProductChart bil c k) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [ht]
    ring
  rw [hsum]
  exact mul_ne_zero ha hr

#print axioms binary_product_affine_charts_cover
#print axioms polynomial_open_projection_preserves_binary_products
end PPTRank
