import Suite.FranklV22ShiftMomentConcavity
namespace FranklV22ShiftKernel
open Finset Filter FranklV22ShiftMomentConcavity
open scoped Topology
noncomputable section
variable {J : Type*} [Fintype J]

def functional (f : ℝ→ℝ) (x L p : J→ℝ) : ℝ :=
  (∑ i,∑ j,p i*p j*f (x i*x j)) - ∑ i,p i*L i

/-- A pointwise limiting expansion of the kernel induces the required
negative-square expansion for the actual two independent draws. -/
theorem kernel_expansion (f : ℝ→ℝ) (coef : ℕ→ℝ) (x v L p : J→ℝ) (m : ℝ)
    (hm : ∑ i,p i*x i = m)
    (hf : ∀ i j, Tendsto (fun N => x i*v j+v i*x j -
      ∑ n∈range N,coef n*(x i*x j)^n) atTop (𝓝 (f (x i*x j)))) :
    Tendsto (fun N => linearWeighted (fun i => 2*m*v i-L i) p-negSquares coef x p N)
      atTop (𝓝 (functional f x L p)) := by
  have hlim : Tendsto (fun N => (∑ i,∑ j,p i*p j*(x i*v j+v i*x j -
        ∑ n∈range N,coef n*(x i*x j)^n)) - ∑ i,p i*L i) atTop
      (𝓝 (functional f x L p)) :=
    (tendsto_finset_sum _ (fun i _ => tendsto_finset_sum _
      (fun j _ => tendsto_const_nhds.mul (hf i j)))).sub tendsto_const_nhds
  convert hlim using 1
  ext N
  have hp (n : ℕ) : (∑ i,∑ j,p i*p j*(coef n*(x i*x j)^n)) =
      coef n*moment x p n^2 := by
    unfold moment
    rw [pow_two,mul_sum,mul_sum]
    apply sum_congr rfl
    intro i _
    rw [sum_mul,mul_sum]
    apply sum_congr rfl
    intro j _
    rw [mul_pow]
    ring
  have ht : (∑ i,∑ j,p i*p j*(x i*v j+v i*x j)) =
      (∑ i,p i*x i)*(∑ j,p j*v j)+(∑ i,p i*v i)*(∑ j,p j*x j) := by
    rw [sum_mul,sum_mul,←sum_add_distrib]
    apply sum_congr rfl
    intro i _
    rw [mul_sum,mul_sum,←sum_add_distrib]
    apply sum_congr rfl
    intro j _
    ring
  have hsum :
      (∑ i,∑ j,p i*p j*(∑ n∈range N,coef n*(x i*x j)^n)) =
      ∑ n∈range N,coef n*moment x p n^2 := by
    simp only [mul_sum]
    simp_rw [sum_comm (s := (univ : Finset J)) (t := range N)]
    apply sum_congr rfl
    intro n _
    exact hp n
  simp only [mul_sub, sum_sub_distrib]
  rw [ht, hsum, hm]
  have hlinear : linearWeighted (fun i => 2*m*v i-L i) p =
      2*m*(∑ i,p i*v i) - ∑ i,p i*L i := by
    unfold linearWeighted
    rw [mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl (fun _ _ => by ring)
  rw [hlinear]
  unfold negSquares
  ring

end
end FranklV22ShiftKernel
#print axioms FranklV22ShiftKernel.kernel_expansion
