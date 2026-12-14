import Suite.RankV10RankOneSquareNormTrace
import Mathlib.Analysis.InnerProductSpace.Adjoint
namespace PPTRank
open scoped BigOperators InnerProductSpace
set_option maxHeartbeats 3600000
private theorem image_square_sum_eq_adjoint_square_sum
    {E F I J : Type*} [Fintype I] [Fintype J]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (A : E →L[ℂ] F) (e : OrthonormalBasis I ℂ E) (b : OrthonormalBasis J ℂ F) :
    (∑ i, ‖A (e i)‖^2) = ∑ j, ‖A.adjoint (b j)‖^2 := by
  classical
  calc
    _ = ∑ i, ∑ j, ‖⟪b j,A (e i)⟫_ℂ‖^2 := by
      exact Finset.sum_congr rfl fun i _ => (b.sum_sq_norm_inner _).symm
    _ = ∑ j, ∑ i, ‖⟪e i,A.adjoint (b j)⟫_ℂ‖^2 := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro i _
      rw [norm_inner_symm (𝕜:=ℂ) (b j) (A (e i)),←ContinuousLinearMap.adjoint_inner_right A]
    _ = _ := Finset.sum_congr rfl fun j _ => e.sum_sq_norm_inner _

/-- Basis-independence of the actual sum of squared images, obtained
from Parseval in source and target rather than an assumed trace. -/
theorem actual_operator_basis_square_sum_independent
    {E F I J : Type*} [Fintype I] [Fintype J]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
    (A : E →L[ℂ] F) (u : OrthonormalBasis I ℂ E) (v : OrthonormalBasis J ℂ E) :
    (∑ i, ‖A (u i)‖^2) = ∑ j, ‖A (v j)‖^2 := by
  classical
  letI : CompleteSpace E := FiniteDimensional.complete ℂ E
  letI : CompleteSpace F := FiniteDimensional.complete ℂ F
  let b := stdOrthonormalBasis ℂ F
  exact (image_square_sum_eq_adjoint_square_sum A u b).trans
    (image_square_sum_eq_adjoint_square_sum A v b).symm
#print axioms actual_operator_basis_square_sum_independent

/-- If two unit vectors attain the full positive squared-image trace
of one actual operator restricted to a group, they are parallel. -/
theorem full_positive_image_trace_unit_attainers_are_collinear
    {E F I : Type*} [Fintype I]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
    (A : E →L[ℂ] F) (b : OrthonormalBasis I ℂ E)
    (x y : E) (hx : ‖x‖=1) (hy : ‖y‖=1) (hAx : A x≠0)
    (hitx : ‖A x‖^2=∑ j, ‖A (b j)‖^2)
    (hity : ‖A y‖^2=∑ j, ‖A (b j)‖^2) :
    y ∈ Submodule.span ℂ ({x}:Set E) := by
  classical
  have hON : Orthonormal ℂ ((↑) : ({x}:Set E) → E) := by
    rw [orthonormal_iff_ite]
    intro i j
    have hi : (i:E)=x := Set.mem_singleton_iff.mp i.2
    have hj : (j:E)=x := Set.mem_singleton_iff.mp j.2
    have he : i=j := Subtype.ext (hi.trans hj.symm)
    rw [hi,hj,if_pos he,inner_self_eq_norm_sq_to_K,hx]
    norm_num
  obtain ⟨D,d,hD,hd⟩ := hON.exists_orthonormalBasis_extension
  let i₀ : D := ⟨x,hD (by simp)⟩
  have hd₀ : d i₀=x := congrFun hd i₀
  have hSum : (∑ i : D, ‖A (d i)‖^2)=‖A (d i₀)‖^2 := by
    rw [actual_operator_basis_square_sum_independent A d b,←hitx,hd₀]
  have hImg (i : D) (hi : i≠i₀) : A (d i)=0 := by
    have hh := Finset.sum_erase_add (s:=Finset.univ) (fun i : D => ‖A (d i)‖^2)
      (Finset.mem_univ i₀)
    have hZ : (∑ j ∈ Finset.univ.erase i₀, ‖A (d j)‖^2)=0 := by
      change (∑ j ∈ Finset.univ.erase i₀, ‖A (d j)‖^2)+‖A (d i₀)‖^2 = _ at hh
      rw [hSum] at hh
      exact add_right_cancel (hh.trans (zero_add _).symm)
    have hp := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg ‖A (d j)‖)).mp hZ i
      (Finset.mem_erase.mpr ⟨hi,Finset.mem_univ i⟩)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hp)
  let c (i : D) := ⟪d i,y⟫_ℂ
  have hE : ∑ i, c i • d i=y := d.sum_repr' y
  have Ay : A y=c i₀ • A x := by
    have h := congrArg A hE
    simp only [map_sum,map_smul] at h
    rw [Finset.sum_eq_single i₀ (fun i _ hi => by rw [hImg i hi,smul_zero]) (by simp),hd₀] at h
    exact h.symm
  have hn : ‖c i₀‖^2=1 := by
    have h := hity.trans hitx.symm
    rw [Ay,norm_smul,mul_pow] at h
    have hp : 0<‖A x‖^2 := pow_pos (norm_pos_iff.mpr hAx) _
    nlinarith [mul_right_cancel₀ (ne_of_gt hp) (h.trans (one_mul _).symm)]
  have hc (i : D) (hi : i≠i₀) : c i=0 := by
    have H := d.sum_sq_norm_inner y
    change (∑ j, ‖c j‖^2)=‖y‖^2 at H
    have hh := Finset.sum_erase_add (s:=Finset.univ) (fun j : D => ‖c j‖^2)
      (Finset.mem_univ i₀)
    change (∑ j ∈ Finset.univ.erase i₀, ‖c j‖^2)+‖c i₀‖^2=(∑ j, ‖c j‖^2) at hh
    rw [H,hy,hn] at hh
    have hZ : (∑ j ∈ Finset.univ.erase i₀, ‖c j‖^2)=0 := by linarith
    have hp := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg ‖c j‖)).mp hZ i
      (Finset.mem_erase.mpr ⟨hi,Finset.mem_univ i⟩)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hp)
  rw [Finset.sum_eq_single i₀ (fun i _ hi => by rw [hc i hi,zero_smul]) (by simp),hd₀] at hE
  exact Submodule.mem_span_singleton.mpr ⟨c i₀,hE⟩
#print axioms full_positive_image_trace_unit_attainers_are_collinear
end PPTRank
