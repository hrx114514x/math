import Suite.RankV10ActualPencilLineBudget
import Suite.RankV10AffineChartAdaptedBasis

namespace PPTRank
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 2200000
local instance : Infinite ℂ := Infinite.of_injective (fun n : ℕ => (n : ℂ)) Nat.cast_injective

/-- The source line bound applies to every actual nonconstant affine
line in the chart containing the full finite crossed-Gram zero locus.
Existence of a full-rank slice on that line is proved from finiteness. -/
theorem crossed_gram_actual_chart_line_nullity_sum_le
    {A B E J : Type*} [Fintype J]
    [AddCommGroup A] [Module ℂ A]
    [AddCommGroup B] [Module ℂ B] [FiniteDimensional ℂ B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    (C : A →ₗ[ℂ] B →ₗ[ℂ] E) (hE : Module.finrank ℂ E = Module.finrank ℂ B+1)
    (L : A →ₗ[ℂ] ℂ) (a₀ : A) (d : (Fin 2 → ℂ) ≃ₗ[ℂ] LinearMap.ker L)
    (t : Finset (Fin 2 → ℂ))
    (ht : ∀ x, (∃ y, y ≠ 0 ∧ C (a₀+(d x : A)) y = 0) → x ∈ t)
    (u v : Fin 2 → ℂ) (hv : v ≠ 0) (s : J → ℂ) (hs : Function.Injective s) :
    (∑ j, Module.finrank ℂ (LinearMap.ker (C (a₀+(d (u+s j • v) : A))))) ≤ Module.finrank ℂ B := by
  classical
  let n := Module.finrank ℂ B
  let b := Module.finBasis ℂ B
  let f := Module.finBasisOfFinrankEq ℂ E hE
  let T := C a₀
  let U := C (d (Pi.single 0 1) : A)
  let V := C (d (Pi.single 1 1) : A)
  let q (r : ℂ) : Fin 2 → ℂ := u+r • v
  have hq : Function.Injective q := by
    intro r z h
    have he : r • v = z • v := add_left_cancel h
    have hh : (r-z) • v = 0 := by rw [sub_smul,he,sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp hh).resolve_right hv)
  have hfinite : (q ⁻¹' (t : Set (Fin 2 → ℂ))).Finite := t.finite_toSet.preimage hq.injOn
  obtain ⟨z,hz⟩ := hfinite.exists_not_mem
  have hSlice (x : Fin 2 → ℂ) : C (a₀+(d x : A)) = T+x 0 • U+x 1 • V := by
    rw [affine_chart_direction_coordinates L d x]
    simp [T,U,V,map_add,map_smul]
    abel
  have hFull : Function.Injective (T+(q z) 0 • U+(q z) 1 • V) := by
    rw [← hSlice]
    apply LinearMap.ker_eq_bot.mp
    rw [LinearMap.ker_eq_bot']
    intro y hy
    by_contra hn
    exact hz (ht (q z) ⟨y,hn,hy⟩)
  have h := actual_affine_pencil_line_nullity_sum_le b f T U V u v z hFull s hs
  calc
    _ = ∑ j, Module.finrank ℂ (LinearMap.ker (T+(u+s j • v) 0 • U+(u+s j • v) 1 • V)) := by
      apply Finset.sum_congr rfl
      intro j _
      exact congrArg (fun W : B →ₗ[ℂ] E => Module.finrank ℂ (LinearMap.ker W)) (hSlice (u+s j • v))
    _ ≤ _ := h

#print axioms crossed_gram_actual_chart_line_nullity_sum_le
end PPTRank
