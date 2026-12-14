import Suite.MatroidTightExceptionBudget
open scoped BigOperators
namespace MatroidBounds
noncomputable section
variable {V : Type} [DecidableEq V]

/-- On an active group's at-most-four moving variables, bounded
nonnegative mixed terms imply curvature >= -3ε‖z‖². Thus the
private_slots convex correction 4ε‖z‖² makes total curvature nonnegative. -/
theorem private_four_variable_curvature
    (S : Finset V) (z : V → ℝ) (mixed : V → V → ℝ)
    (ε : ℝ) (hε : 0≤ε) (hS : S.card≤4)
    (hMixed : ∀ v∈S,∀ u∈S,u≠v → 0≤mixed v u ∧ mixed v u≤ε) :
    0≤(∑ v ∈ S,∑ u ∈ S.erase v,mixed v u*z v*z u)+4*ε*(∑ v ∈ S,(z v)^2) := by
  classical
  have hPair (v : V) (hv : v∈S) (u : V) (hu : u∈S.erase v) :
      -(ε*((z v)^2+(z u)^2)/2) ≤ mixed v u*z v*z u := by
    have hm := hMixed v hv u (Finset.mem_erase.mp hu).2 (Finset.mem_erase.mp hu).1
    have hSquare := sq_nonneg (z v+z u)
    have hNon := add_nonneg (sq_nonneg (z v)) (sq_nonneg (z u))
    have hA : mixed v u*(-((z v)^2+(z u)^2)/2) ≤ mixed v u*(z v*z u) :=
      mul_le_mul_of_nonneg_left (by nlinarith only [hSquare]) hm.1
    have hB := mul_le_mul_of_nonneg_right hm.2 hNon
    nlinarith only [hA,hB]
  have hBound := Finset.sum_le_sum (s := S) (fun v hv =>
    Finset.sum_le_sum (s := S.erase v) (fun u hu => hPair v hv u hu))
  have hSwap : (∑ v ∈ S,∑ u ∈ S.erase v,(z u)^2) =
      ∑ v ∈ S,∑ _u ∈ S.erase v,(z v)^2 := by
    have hErase (v : V) : S.erase v = S.filter (fun u => u≠v) := by
      ext u; simp [and_comm]
    simp only [hErase,Finset.sum_filter]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro v _
    apply Finset.sum_congr rfl
    intro u _
    simp only [ne_comm]
  have hDiag (v : V) (hv : v∈S) : (∑ _u ∈ S.erase v,(z v)^2) ≤ 3*(z v)^2 := by
    have hN : (S.erase v).card≤3 := by
      rw [Finset.card_erase_of_mem hv]
      omega
    have hR : ((S.erase v).card:ℝ)≤3 := by exact_mod_cast hN
    simpa using mul_le_mul_of_nonneg_right hR (sq_nonneg (z v))
  have hDiagSum := Finset.sum_le_sum (s := S) hDiag
  rw [← Finset.mul_sum] at hDiagSum
  have hExpand : (∑ v ∈ S,∑ u ∈ S.erase v, -(ε*((z v)^2+(z u)^2)/2)) =
      -(ε/2)*((∑ v ∈ S,∑ _u ∈ S.erase v,(z v)^2)+(∑ v ∈ S,∑ u ∈ S.erase v,(z u)^2)) := by
    simp only [Finset.mul_sum,Finset.sum_add_distrib,mul_add]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro v _
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro u _
    ring
  rw [hExpand,hSwap] at hBound
  have hN := mul_le_mul_of_nonneg_left hDiagSum hε
  have hPos := mul_nonneg hε (Finset.sum_nonneg (s := S) (fun v _ => sq_nonneg (z v)))
  nlinarith only [hBound,hN,hPos]

#print axioms private_four_variable_curvature
end
end MatroidBounds
