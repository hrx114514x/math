import Suite.RankV10ActualSaturatedCommutingChartProductRow
import Suite.RankV10CommonAffineGraphCoordinateSystem
import Suite.RankV10ActualOffAxisInPencilRange
import Suite.RankV10SeparatedChartRowOriginalLinearFactors
import Suite.RankV10ActualProjectiveChartFiberPreservation
namespace PPTRank
open scoped Matrix BigOperators InnerProductSpace Classical
set_option maxHeartbeats 3900000
/-- Coordinate-free assembly of the actual commuting-axis contradiction:
projective incidence, actual pencil nullities and actual normal coordinate
subspaces give two linear factors in the original Gram map. -/
theorem actual_projective_commuting_axis_configuration_has_factored_gram_row
    {A B F I : Type*} [AddCommGroup A] [Module ℂ A] [FiniteDimensional ℂ A]
    [AddCommGroup B] [Module ℂ B] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [Fintype I] {n : ℕ} (hA : Module.finrank ℂ A=3)
    (e : Basis (Fin n) ℂ B) (f : OrthonormalBasis (Fin (n+1)) ℂ F)
    (C : A →ₗ[ℂ] B →ₗ[ℂ] F) (x : I → A) (hx : ∀ i, x i≠0)
    (hProjective : ∀ i j (a b : ℂ), a≠0 → b≠0 → a • x i=b • x j → i=j)
    (L : I → Submodule ℂ F) (hNormal : ∀ i, L i=(LinearMap.range (C (x i)))ᗮ)
    (S : I → Set (Fin (n+1))) (hS : ∀ i, L i=Submodule.span ℂ (f '' S i))
    (ell : Fin (n+1) → A →ₗ[ℂ] ℂ) (hEll : ∀ i, ell i≠0)
    (hDistinct : Function.Injective (fun i => LinearMap.ker (ell i)))
    (hExact : ∀ i j, ell i (x j)=0 ↔ i∈S j)
    (hTwo : ∀ i, ∃ j k, j≠k ∧ i∈S j ∧ i∈S k)
    (hPair : ∀ i k, i≠k → ∀ j l, i∈S j → k∈S j → i∈S l → k∈S l → j=l)
    (hMass : ∀ i, n ≤ ∑ j, if i∈S j then Module.finrank ℂ (LinearMap.ker (C (x j))) else 0)
    (inj : ∃ x₀, Function.Injective (C x₀)) :
    ∃ i : Fin (n+1), ∃ l : A →ₗ[ℂ] ℂ, ∃ r : B →ₗ[ℂ] ℂ,
      ∀ a b, ⟪f i,C a b⟫_ℂ=l a*r b := by
  classical
  let J (i : Fin (n+1)) := {j : I // i∈S j}
  letI (i : Fin (n+1)) : Fintype (J i) := inferInstanceAs (Fintype {j : I // i∈S j})
  obtain ⟨Q,d,a,b,hQ,hQd,hAb,hLine⟩ := common_affine_graph_coordinate_system hA x hx ell hEll
    (fun i => by obtain ⟨j,_,_,hj,_⟩ := hTwo i; exact ⟨j,(hExact i j).mpr hj⟩) hDistinct
  let T := C (d 0)
  let U := C (d 1)
  let V := C (d 2)
  let t (i : Fin (n+1)) (j : J i) := (Q (x j.1))⁻¹*d.repr (x j.1) 1
  let z (i : Fin (n+1)) (j : J i) : Fin 2 → ℂ := ![0,a i]+t i j • ![1,b i]
  have hFib (i) (j : J i) := actual_projective_graph_chart_preserves_fibers d Q hQd e f.toBasis
    C (a i) (b i) (x j.1) (hQ j.1) ((hLine i (x j.1)).mp ((hExact i j.1).mpr j.2))
  have ht (i) : Function.Injective (t i) := by
    intro j k H
    have hZ : z i j=z i k := by simp only [z,H]
    have hX := (hFib i j).1
    have hY := (hFib i k).1
    change (Q (x j.1))⁻¹ • x j.1=d 0+(z i j) 0 • d 1+(z i j) 1 • d 2 at hX
    change (Q (x k.1))⁻¹ • x k.1=d 0+(z i k) 0 • d 1+(z i k) 1 • d 2 at hY
    rw [hZ] at hX
    exact Subtype.ext (hProjective j.1 k.1 _ _ (inv_ne_zero (hQ _)) (inv_ne_zero (hQ _)) (hX.trans hY.symm))
  have hAxis (i k) (hik : i≠k) : ∃ j : J i, Pi.single k (1:ℂ) ∈ LinearMap.range
      ((affineCoordinatePencil e f.toBasis T U V).map (MvPolynomial.eval (z i j))).mulVecLin := by
    obtain ⟨j,l,hjl,hj,hl⟩ := hTwo i
    obtain ⟨v,_,hIv,hKv⟩ := two_distinct_axis_nodes_supply_an_off_axis_node S i k hik
      (fun j l hj hk hl hm => hPair i k hik j l hj hk hl hm) j l hjl hj hl
    let v' : J i := ⟨v,hIv⟩
    have hN : (LinearMap.range (T+(z i v') 0 • U+(z i v') 1 • V))ᗮ =
        Submodule.span ℂ (f '' S v) :=
      (hFib i v').2.1.trans ((hNormal v).symm.trans (hS v))
    exact ⟨v',missing_normal_axis_in_actual_pencil_range e f T U V (z i v') k (S v) hN hKv⟩
  have hSat (i) : n ≤ ∑ j : J i, Module.finrank ℂ (LinearMap.ker
      ((affineCoordinatePencil e f.toBasis T U V).map (MvPolynomial.eval (z i j))).mulVecLin) := by
    have hK (j : J i) : Module.finrank ℂ (LinearMap.ker
      ((affineCoordinatePencil e f.toBasis T U V).map (MvPolynomial.eval (z i j))).mulVecLin)
        =Module.finrank ℂ (LinearMap.ker (C (x j.1))) := (hFib i j).2.2
    simp only [hK]
    rw [←Finset.sum_subtype (Finset.univ.filter (fun j => i∈S j)) (by simp)
      (fun j => Module.finrank ℂ (LinearMap.ker (C (x j)))),Finset.sum_filter]
    exact hMass i
  obtain ⟨x₀,hx₀⟩ := inj
  let z₀ : Option (Fin 2) → ℂ := Option.elim' (d.repr x₀ 0) ![d.repr x₀ 1,d.repr x₀ 2]
  have hZ₀ : z₀ none • T+z₀ (some 0) • U+z₀ (some 1) • V=C x₀ := by
    have H := congrArg C (d.sum_repr x₀)
    simpa [Fin.sum_univ_three,z₀,T,U,V,map_add,map_smul] using H
  obtain ⟨i,c,h⟩ := actual_saturated_commuting_chart_forces_product_pencil_row e f.toBasis
    T U V a b J t ht hAb hSat hAxis z₀ (hZ₀.symm ▸ hx₀)
  obtain ⟨l,r,H⟩ := separated_chart_row_has_original_linear_factors d e f C i (a i) (b i) c h
  exact ⟨i,l,r,H⟩
#print axioms actual_projective_commuting_axis_configuration_has_factored_gram_row
end PPTRank
