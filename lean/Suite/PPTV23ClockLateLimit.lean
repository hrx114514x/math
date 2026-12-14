import Suite.PPTV23ClockConcentration
import Suite.PPTV23PSDUniformEntries
import Suite.PPTV22PerturbationStable

namespace LeanSuite.PPTSlot
open Filter
open scoped Matrix BigOperators ComplexOrder Topology
noncomputable section
variable {A : Type} [Fintype A] [DecidableEq A]
local notation "M" => Matrix A A ℂ

/-- A single fixed matrix family suffices: CPTP Choi matrices supply
bound b on every entry, so the moment bound controls the literal
fixed-dimensional clock-discard limit. -/
theorem clock_wrap_average_entry_error (X : ℕ→M) (b : ℝ) (b0 : 0≤b)
    (bounded : ∀ n i j, ‖X n i j‖≤b)
    (m K : ℕ) (k : 0<K) (Y : M)
    (h : HasSum (fun n : ℕ => poissonWeight (((m:ℝ)+1/2)*K) n • X (n/K)) Y)
    (i j : A) :
    ‖Y i j-X m i j‖ ≤ (2*b)*(4*(m:ℝ)+2)/(K:ℝ) := by
  let lam := ((m:ℝ)+1/2)*K
  let w := poissonWeight lam
  have lam0 : 0≤lam := by dsimp [lam]; positivity
  have weigh0 (n) : 0≤w n := poissonWeight_nonneg _ lam0 _
  let D (n : ℕ) := (w n:ℂ) * (X (n/K) i j - X m i j)
  have bsm (n : ℕ) : ‖D n‖ ≤ if n/K≠m then (2*b)*w n else 0 := by
    by_cases eq : n/K=m
    · simp [D,eq]
    · simp only [D,if_pos eq,norm_mul,Complex.norm_real,Real.norm_of_nonneg (weigh0 n)]
      rw [mul_comm (2*b)]
      apply mul_le_mul_of_nonneg_left _ (weigh0 n)
      calc
        _ ≤ ‖X (n/K) i j‖+‖X m i j‖ := norm_sub_le _ _
        _ ≤ _ := by linarith [bounded (n/K) i j,bounded m i j]
  have ws : Summable w := poissonWeight_summable _
  have good : HasSum (fun n => (w n:ℂ)*X (n/K) i j) (Y i j) := by
    have he : Continuous (fun Z : M => Z i j) := by fun_prop
    let proj : M→ₗ[ℂ]ℂ := LinearMap.proj j ∘ₗ LinearMap.proj i
    exact h.map (proj.restrictScalars ℝ) he
  have subtract : HasSum (fun n => (w n:ℂ)*X m i j) (X m i j) := by
    have hse := ws.hasSum.smul_const (X m i j)
    rw [poissonWeight_tsum] at hse
    simpa only [one_smul] using hse
  have hh : HasSum D (Y i j-X m i j) := by
    simpa only [D,mul_sub] using good.sub subtract
  let bfun (n : ℕ) := if n/K≠m then w n else 0
  have bfun0 (n : ℕ) : 0≤bfun n := by dsimp [bfun]; split <;> first | exact le_rfl | exact weigh0 n
  have bs : Summable bfun := Summable.of_nonneg_of_le bfun0
    (fun n => by dsimp [bfun]; split <;> simp [weigh0 n]) ws
  have bp : Summable (fun n => (2*b)*bfun n) := bs.mul_left _
  have bn (n : ℕ) : ‖D n‖≤(2*b)*bfun n := by
    by_cases e : n/K=m <;> simpa [bfun,e] using bsm n
  have nd : Summable fun n => ‖D n‖ := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) bn bp
  calc
    _ = ‖∑' n,D n‖ := congrArg norm hh.tsum_eq.symm
    _ ≤ ∑' n,‖D n‖ := norm_tsum_le_tsum_norm nd
    _ ≤ ∑' n,(2*b)*bfun n := nd.tsum_le_tsum bn bp
    _ ≤ _ := by
      rw [tsum_mul_left,mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (cyclic_clock_wrap_count_concentrates m K k) (by positivity)

#print axioms clock_wrap_average_entry_error
end
end LeanSuite.PPTSlot
