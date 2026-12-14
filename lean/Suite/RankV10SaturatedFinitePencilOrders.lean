import Suite.RankV10SaturatedAffinePencilCommonAnnihilator
import Suite.RankV10ActualPencilLineBudget
namespace PPTRank
open scoped Matrix BigOperators Polynomial Classical
set_option maxHeartbeats 3700000
private theorem saturated_linear_pencil_minor_degree {n : ℕ} (U V : Matrix (Fin n) (Fin n) ℂ) :
    (affinePolynomialPencil U V).det.natDegree ≤ n := by
  classical
  rw [Matrix.det_apply']
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro e _
  have hsign : (↑(↑(Equiv.Perm.sign e) : ℤ) : ℂ[X]).natDegree = 0 := by
    rw [show (↑(↑(Equiv.Perm.sign e) : ℤ) : ℂ[X]) =
      Polynomial.C (↑(↑(Equiv.Perm.sign e) : ℤ) : ℂ) by simp,Polynomial.natDegree_C]
  apply (Polynomial.natDegree_mul_le).trans
  rw [hsign,zero_add]
  apply (Polynomial.natDegree_prod_le _ _).trans
  calc
    _ ≤ ∑ i : Fin n, 1 := by
      apply Finset.sum_le_sum
      intro i _
      apply (Polynomial.natDegree_add_le _ _).trans
      refine max_le_iff.mpr ⟨by simp [affinePolynomialPencil],?_⟩
      exact Polynomial.natDegree_mul_le.trans (by simp)
    _ = n := by simp


/-- A family of actual jet orders of total n in a degree-n tall
affine pencil forces a fixed nonzero common left kernel. -/
theorem saturated_finite_pencil_orders_force_fixed_annihilator
    {n : ℕ} {J : Type*} [Fintype J]
    (U V : Matrix (Fin (n+1)) (Fin n) ℂ) (t : J→ℂ)
    (hinj : Function.Injective t) (k : J→ℕ) (hk : (∑ j,k j)=n)
    (horders : ∀ (j : J) (i : Fin (n+1)), (Polynomial.X-Polynomial.C (t j))^(k j) ∣
      ((affinePolynomialPencil U V).submatrix i.succAbove id).det)
    (hn : ∃ i : Fin (n+1), ((affinePolynomialPencil U V).submatrix i.succAbove id).det≠0) :
    ∃ a : Fin (n+1)→ℂ, a≠0 ∧ Uᵀ *ᵥ a=0 ∧ Vᵀ *ᵥ a=0 := by
  classical
  let f (j : J) := (Polynomial.X-Polynomial.C (t j))^(k j)
  let p := ∏ j,f j
  have hN (j : J) : f j≠0 := pow_ne_zero _ (Polynomial.X_sub_C_ne_zero _)
  have hp : p≠0 := Finset.prod_ne_zero_iff.mpr (fun j _ => hN j)
  have hdeg : p.natDegree=n := by
    rw [show p=∏ j,f j from rfl,Polynomial.natDegree_prod _ _ (fun j _ => hN j),←hk]
    apply Finset.sum_congr rfl
    intro j _
    rw [show f j=(Polynomial.X-Polynomial.C (t j))^(k j) from rfl,
      Polynomial.natDegree_pow,Polynomial.natDegree_X_sub_C,mul_one]
  have hcop (i j : J) (hij : i≠j) : IsCoprime (f i) (f j) := by
    apply IsCoprime.pow
    have hne : t j-t i≠0 := sub_ne_zero.mpr (fun H => hij.symm (hinj H))
    refine ⟨Polynomial.C ((t j-t i)⁻¹),-Polynomial.C ((t j-t i)⁻¹),?_⟩
    calc
      _ = Polynomial.C ((t j-t i)⁻¹) *
        ((Polynomial.X-Polynomial.C (t i))-(Polynomial.X-Polynomial.C (t j))) := by ring
      _ = Polynomial.C ((t j-t i)⁻¹)*Polynomial.C (t j-t i) := by rw [map_sub]; ring
      _ = 1 := by rw [← map_mul,inv_mul_cancel₀ hne,map_one]
  have hdiv (i : Fin (n+1)) : p∣signedTallMaximalMinors (affinePolynomialPencil U V) i := by
    apply Finset.prod_dvd_of_coprime (fun a _ b _ hab => hcop a b hab)
    intro j _
    exact dvd_mul_of_dvd_right (horders j i) _
  have hdeg' (i : Fin (n+1)) : (signedTallMaximalMinors (affinePolynomialPencil U V) i).natDegree≤n := by
    unfold signedTallMaximalMinors
    apply Polynomial.natDegree_mul_le.trans
    have h0 : ((-1:ℂ[X])^(i:ℕ)).natDegree=0 := by
      rw [Polynomial.natDegree_pow]
      simp
    rw [h0,zero_add]
    exact saturated_linear_pencil_minor_degree (U.submatrix i.succAbove id) (V.submatrix i.succAbove id)
  obtain ⟨i,hi⟩ := hn
  exact saturated_common_cofactor_factor_gives_fixed_pencil_annihilator U V p hdeg hp hdiv hdeg'
    ⟨i,mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) hi⟩
#print axioms saturated_finite_pencil_orders_force_fixed_annihilator
end PPTRank
