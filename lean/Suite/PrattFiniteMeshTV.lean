import Mathlib.Data.Real.Basic
import Mathlib.Tactic

namespace PrattFiniteMeshTV
open scoped BigOperators

variable {ι : Type*} [Fintype ι]

def common (a b : ι → ℝ) (i : ι) : ℝ := min (a i) (b i)

def residual (a b : ι → ℝ) : ℝ := 1 - ∑ i, common a b i

noncomputable def coupling (a b : ι → ℝ) (i j : ι) : ℝ := by
  classical
  exact (if i=j then common a b i else 0) +
    (a i-common a b i)*(b j-common a b j)/residual a b

theorem actual_mesh_coupling (a b x : ι → ℝ) (R : ℝ)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (ha1 : ∑ i, a i = 1) (hb1 : ∑ i, b i = 1)
    (hx : ∀ i, x i ∈ Set.Icc (-R) R) :
    (∀ i j, 0 ≤ coupling a b i j) ∧
    (∀ i, ∑ j, coupling a b i j = a i) ∧
    (∀ j, ∑ i, coupling a b i j = b j) ∧
    (∑ i, ∑ j, coupling a b i j * (x i-x j)^2) ≤ (2*R)^2 * residual a b := by
  classical
  let c := common a b
  let u : ι → ℝ := fun i => a i-c i
  let v : ι → ℝ := fun i => b i-c i
  let r := residual a b
  have hc (i : ι) : 0 ≤ c i := le_min (ha i) (hb i)
  have hu (i : ι) : 0 ≤ u i := sub_nonneg.mpr (min_le_left _ _)
  have hv (i : ι) : 0 ≤ v i := sub_nonneg.mpr (min_le_right _ _)
  have U : ∑ i, u i = r := by simp [u,c,r,residual,Finset.sum_sub_distrib,ha1]
  have V : ∑ i, v i = r := by simp [v,c,r,residual,Finset.sum_sub_distrib,hb1]
  have r0 : 0 ≤ r := U ▸ Finset.sum_nonneg fun i _ => hu i
  let e : ι → ι → ℝ := fun i j => u i*v j/r
  have he (i j : ι) : 0 ≤ e i j := div_nonneg (mul_nonneg (hu i) (hv j)) r0
  have atom (i j : ι) : coupling a b i j = (if i=j then c i else 0)+e i j := rfl
  have row (i : ι) : ∑ j, e i j = u i := by
    have E : ∑ j, e i j = u i*r/r := by
      simp [e,div_eq_mul_inv,← Finset.sum_mul,← Finset.mul_sum,V]
    rw [E]
    by_cases h : r=0
    · have Z : u i ≤ ∑ j, u j :=
        Finset.single_le_sum (fun k _ => hu k) (Finset.mem_univ i)
      have ui : u i = 0 := le_antisymm (by rwa [U,h] at Z) (hu i)
      simp [h,ui]
    · exact mul_div_cancel_right₀ _ h
  have col (j : ι) : ∑ i, e i j = v j := by
    have E : ∑ i, e i j = r*v j/r := by
      simp [e,div_eq_mul_inv,← Finset.sum_mul,U]
    rw [E,mul_comm r]
    by_cases h : r=0
    · have Z : v j ≤ ∑ i, v i :=
        Finset.single_le_sum (fun k _ => hv k) (Finset.mem_univ j)
      have vj : v j = 0 := le_antisymm (by rwa [V,h] at Z) (hv j)
      simp [h,vj]
    · exact mul_div_cancel_right₀ _ h
  refine ⟨fun i j => ?_, fun i => ?_, fun j => ?_, ?_⟩
  · rw [atom]
    exact add_nonneg (by split <;> simp [hc]) (he i j)
  · simp only [atom,Finset.sum_add_distrib,row]
    rw [show (∑ j, if i=j then c i else 0) = c i by simp [eq_comm]]
    simp [u]
  · simp only [atom,Finset.sum_add_distrib,col]
    rw [show (∑ i, if i=j then c i else 0) = c j by simp]
    simp [v]
  · have vanish (i j : ι) : coupling a b i j * (x i-x j)^2 = e i j * (x i-x j)^2 := by
      rw [atom]
      split_ifs with h
      · subst j
        simp
      · simp
    have bound (i j : ι) : (x i-x j)^2 ≤ (2*R)^2 := by
      have h1 : -(2*R) ≤ x i-x j := by linarith [(hx i).1,(hx j).2]
      have h2 : x i-x j ≤ 2*R := by linarith [(hx i).2,(hx j).1]
      nlinarith [mul_nonneg (sub_nonneg.mpr h2) (sub_nonneg.mpr h1)]
    simp_rw [vanish]
    calc
      (∑ i, ∑ j, e i j * (x i-x j)^2)
        ≤ ∑ i, ∑ j, e i j * (2*R)^2 :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
            mul_le_mul_of_nonneg_left (bound i j) (he i j)
      _ = (2*R)^2 * residual a b := by
        simp_rw [← Finset.sum_mul,row,U,mul_comm r]
        rfl

theorem twice_residual_eq_sum_abs (a b : ι → ℝ)
    (ha1 : ∑ i, a i = 1) (hb1 : ∑ i, b i = 1) :
    2*residual a b = ∑ i, |a i-b i| := by
  have P (i : ι) : |a i-b i| = a i+b i-2*common a b i := by
    rcases le_total (a i) (b i) with h|h
    · rw [abs_of_nonpos (sub_nonpos.mpr h),common,min_eq_left h]
      ring
    · rw [abs_of_nonneg (sub_nonneg.mpr h),common,min_eq_right h]
      ring
  simp_rw [P,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,ha1,hb1,residual]
  ring

end PrattFiniteMeshTV

#print axioms PrattFiniteMeshTV.actual_mesh_coupling
#print axioms PrattFiniteMeshTV.twice_residual_eq_sum_abs
