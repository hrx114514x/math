import Suite.RankV10ChartHilbertDefect
import Suite.RankV10LineExcludesCommonFactor
import Suite.RankV10StableAffineHilbert
import Suite.RankV10HomogeneousMaximalMinorIdeal

namespace PPTRank
open MvPolynomial
open scoped Matrix BigOperators
set_option maxHeartbeats 2500000

/-- A degree-one (n+1)×n pencil on the actual affine two-variable
chart has total affine determinantal length n(n+1)/2 if there is no
rank drop at infinity. The proof counts the explicit exact cofactor
syzygy and then transfers high homogeneous degree to the affine ring. -/
theorem affine_determinantal_total_length
    {n : ℕ} (A : Matrix (Fin (n+1)) (Fin n) (MvPolynomial (Option (Fin 2)) ℂ))
    (hA : ∀ i j, (A i j).IsHomogeneous 1)
    (hLine : ∀ x : Option (Fin 2) → ℂ, x none = 0 → x ≠ 0 →
      ∃ j : Fin (n+1), eval x (A.submatrix j.succAbove id).det ≠ 0) :
    Module.finrank ℂ (MvPolynomial (Fin 2) ℂ ⧸ (signedMaximalMinorIdeal A).map dehomAtOne) =
      (n+1).choose 2 := by
  classical
  let σ := Option (Fin 2)
  let u : σ → ℂ := Option.elim' 0 (fun i : Fin 2 => if i = 0 then 1 else 0)
  let v : σ → ℂ := Option.elim' 0 (fun i : Fin 2 => if i = 1 then 1 else 0)
  have hu (t : ℂ) : u+t • v ≠ 0 := by
    intro h
    have he := congrFun h (some (0 : Fin 2))
    simp [u,v] at he
  have hv (t : ℂ) : t • u+v ≠ 0 := by
    intro h
    have he := congrFun h (some (1 : Fin 2))
    simp [u,v] at he
  have hlow (r s : ℂ) (h0 : r • u + s • v ≠ 0) :=
    hLine (r • u + s • v) (by simp [u,v]) h0
  have hcop := homogeneous_family_nonvanishing_on_projective_line_is_coprime
    (fun i : Fin (n+1) => (A.submatrix i.succAbove id).det) (fun _ => n)
    (fun i => determinant_of_homogeneous_linear_forms _ (fun j k => hA (i.succAbove j) k))
    u v hu hv hlow
  obtain ⟨j,hj⟩ := hLine u rfl (by simpa using hu 0)
  have hdet : (A.submatrix j.succAbove id).det ≠ 0 := fun h => hj (by simp [h])
  let I := signedMaximalMinorIdeal A
  obtain ⟨hI,hR⟩ := homogeneous_maximal_minor_ideal_and_range A hA
  have hc : Fintype.card σ = 3 := by simp [σ]
  letI (d : ℕ) : FiniteDimensional ℂ (homogeneousSubmodule σ ℂ d) :=
    Module.finite_of_finrank_pos (by rw [homogeneous_card_three_finrank hc]; exact Nat.choose_pos (by omega))
  have hinf : zeroLocus (I ⊔ Ideal.span {X none}) ⊆ ({0} : Set (σ → ℂ)) := by
    intro x hx
    change x = 0
    by_contra hn
    have h0 : x none = 0 := by
      have H := hx (X none) ((le_sup_right : Ideal.span {X none} ≤ I ⊔ Ideal.span {X none}) (Ideal.subset_span (Set.mem_singleton _)))
      simpa using H
    obtain ⟨i,hi⟩ := hLine x h0 hn
    have hm : (-1 : MvPolynomial σ ℂ)^(i:ℕ) * (A.submatrix i.succAbove id).det ∈ I :=
      Ideal.subset_span ⟨i,rfl⟩
    have he := hx _ ((le_sup_left : I ≤ I ⊔ Ideal.span {X none}) hm)
    simp only [map_mul,map_pow,map_neg,map_one] at he
    exact (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) hi) he
  apply stable_homogeneous_hilbert_is_affine_finrank I hI hinf (n+1) _
  intro D hD
  obtain ⟨d,rfl⟩ : ∃ d, D = d+n+1 := ⟨D-(n+1),by omega⟩
  rw [hR]
  exact three_card_maximal_minor_graded_hilbert_defect_coprime hc d A hA j hdet hcop

#print axioms affine_determinantal_total_length
end PPTRank
