import Suite.RankV10ActualSaturatedCommutingChartProductRow
import Suite.RankV10ActualOffAxisInPencilRange
import Suite.RankV10LiteralProductFromSeparatedPencilRow
namespace PPTRank
open scoped Matrix InnerProductSpace BigOperators
set_option maxHeartbeats 3200000
/-- Literal contradiction at the end of the source commuting-axis case:
the genuinely evaluated normal spaces, pair-unique incidences and saturated
projective line weights force a product in the actual rank-(n+1) Gram range. -/
theorem actual_saturated_commuting_chart_has_product_in_range
    {B F : Type*} [AddCommGroup B] [Module ℂ B]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    {n : ℕ} (e : Basis (Fin n) ℂ B) (f : OrthonormalBasis (Fin (n+1)) ℂ F)
    (T U V : B →ₗ[ℂ] F) (a b : Fin (n+1) → ℂ)
    (J : Fin (n+1) → Type*) [∀ i, Fintype (J i)] (t : ∀ i, J i → ℂ)
    (ht : ∀ i, Function.Injective (t i))
    (hDistinct : Function.Injective (fun i => (a i,b i)))
    (S : ∀ i, J i → Set (Fin (n+1)))
    (hNormal : ∀ i j, (LinearMap.range
      (T+((![0,a i]+t i j • ![1,b i]) : Fin 2 → ℂ) 0 • U +
      ((![0,a i]+t i j • ![1,b i]) : Fin 2 → ℂ) 1 • V))ᗮ = Submodule.span ℂ (f '' S i j))
    (hOwn : ∀ i j, i∈S i j)
    (hTwo : ∀ i, ∃ j k : J i, j≠k)
    (hPair : ∀ i k, i≠k → ∀ u v : J i, k∈S i u → k∈S i v → u=v)
    (hsat : ∀ i, n ≤ ∑ j : J i, Module.finrank ℂ (LinearMap.ker
      ((affineCoordinatePencil e f.toBasis T U V).map
        (MvPolynomial.eval (![0,a i]+t i j • ![1,b i]))).mulVecLin))
    (z₀ : Option (Fin 2) → ℂ)
    (hinj : Function.Injective (z₀ none • T + z₀ (some 0) • U + z₀ (some 1) • V))
    (hspan : Submodule.span ℂ (Set.range (fun p : Option (Fin 2) × Fin n =>
      (Option.elim' T ![U,V] p.1) (e p.2)))=⊤) :
    let C (a : Option (Fin 2)) (j : Fin n) := (Option.elim' T ![U,V] a) (e j)
    let M := actualGramMatrix (fun p : Option (Fin 2) × Fin n => C p.1 p.2)
    ∃ a : Option (Fin 2) → ℂ, ∃ d : Fin n → ℂ,
      let v : Option (Fin 2) × Fin n → ℂ := fun p => a p.1*d p.2
      v≠0 ∧ v∈LinearMap.range M.mulVecLin := by
  classical
  have haxis (i k) (hi : i≠k) : ∃ j : J i, Pi.single k (1:ℂ) ∈ LinearMap.range
      ((affineCoordinatePencil e f.toBasis T U V).map
        (MvPolynomial.eval (![0,a i]+t i j • ![1,b i]))).mulVecLin := by
    obtain ⟨u,v,huv⟩ := hTwo i
    obtain ⟨j,_,_,hOff⟩ := two_distinct_axis_nodes_supply_an_off_axis_node (S i) i k hi
      (fun _ _ _ hk _ hl => hPair i k hi _ _ hk hl) u v huv (hOwn i u) (hOwn i v)
    exact ⟨j,missing_normal_axis_in_actual_pencil_range e f T U V _ k (S i j) (hNormal i j) hOff⟩
  obtain ⟨i,c,hi⟩ := actual_saturated_commuting_chart_forces_product_pencil_row e f.toBasis
    T U V a b J t ht hDistinct hsat haxis z₀ hinj
  let A : Option (Fin 2) → ℂ := Option.elim' (a i) ![b i,0]
  apply separated_orthonormal_coordinate_row_gives_literal_product e f T U V i A c _ hspan
  intro z j
  simpa [A] using hi z j
#print axioms actual_saturated_commuting_chart_has_product_in_range
end PPTRank
