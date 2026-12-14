import Suite.PPTV23ReversibleExponentPath
import Suite.PPTV23EulerSpectral
import Suite.PPTV23HSSuperHermitian
import Suite.PPTV23SymmetricJumpBalance

namespace LeanSuite.PPTSlot
open Filter
open scoped Matrix BigOperators Matrix.L2OpNorm ComplexOrder Topology
noncomputable section
variable {K : Type} [Fintype K] [DecidableEq K]
local notation "M" => Matrix K K ℂ
local notation "E" => M→ₗ[ℂ]M
local notation "C" => Matrix (K×K) (K×K) ℂ
local notation "J" => PPTChoi.choi

theorem expGenerator_Euler_choi_limit (L : E) (self : HSSelfAdjoint L) (t : ℝ) :
    Tendsto (fun n : ℕ => J (mapPower0 ((LinearMap.id:E)+((t/(n:ℝ):ℝ):ℂ)•L) n))
      atTop (𝓝 (J (expGenerator L t))) := by
  have hL := superMatrix_selfAdjoint_hermitian L self
  have sm : (t•superMatrix L).IsHermitian := by
    change (((t:ℂ)•superMatrix L):C).IsHermitian
    unfold Matrix.IsHermitian
    rw [Matrix.conjTranspose_smul,(show (superMatrix L)ᴴ=superMatrix L from hL)]
    simp
  have h := spectral_euler_power_limit (t•superMatrix L) sm
  have co := (LinearMap.continuous_of_finiteDimensional (superMatrixChoi : C→ₗ[ℂ]C)).continuousAt.tendsto.comp h
  apply co.congr
  intro n
  change superMatrixChoi ((1+((n:ℝ)⁻¹)•(t•superMatrix L))^n)=_
  have e : (1+((n:ℝ)⁻¹)•(t•superMatrix L))=
      superMatrix ((LinearMap.id:E)+((t/(n:ℝ):ℝ):ℂ)•L) := by
    change (1+(((n:ℝ)⁻¹:ℝ):ℂ)•(((t:ℝ):ℂ)•superMatrix L))=_
    rw [show (LinearMap.id:E)=1 from rfl,map_add,map_one,map_smul,smul_smul,← Complex.ofReal_mul]
    congr 2
    ring
  rw [e,superMatrix_power,superMatrixChoi_actual]

theorem expGenerator_unital (L : E) (h : L 1=0) (t : ℝ) : expGenerator L t 1=1 := by
  ext i j
  let obs : M→ₗ[ℂ]ℂ := LinearMap.proj j ∘ₗ LinearMap.proj i
  -- Directly sum the powers on the unit vector; all positive powers vanish.
  have e (n : ℕ) : mapPower0 L (n+1) 1=0 := by
    induction n with
    | zero => simpa [mapPower0] using h
    | succ n ih => rw [mapPower0,LinearMap.comp_apply,ih,map_zero]
  let V := obs.comp (choiApplyObs (1:M))
  have hh := (expGenerator_choi_HasSum L t).map (V.restrictScalars ℝ)
    (LinearMap.continuous_of_finiteDimensional V)
  have EV (F : E) : V (J F)=F 1 i j := by simp [V,obs,choiApplyObs_eval]; rfl
  have f : (fun n : ℕ => V ((t^n/(n.factorial:ℝ))•J (mapPower0 L n))) =
      fun n : ℕ => if n=0 then (1:M) i j else 0 := by
    funext n
    change (V.restrictScalars ℝ) (_•J (mapPower0 L n))=_
    rw [map_smul]
    change _•V (J (mapPower0 L n))=_
    rw [EV]
    cases n with
    | zero => simp [mapPower0]
    | succ n => simp [e]
  change HasSum (fun n : ℕ=>V ((t^n/(n.factorial:ℝ))•J (mapPower0 L n))) (V (J (expGenerator L t))) at hh
  rw [f,EV] at hh
  exact hh.unique (hasSum_ite_eq _ _)

theorem expGenerator_trace_preserving (L : E) (h : ∀ X,(L X).trace=0) (t : ℝ) (X : M) :
    (expGenerator L t X).trace=X.trace := by
  let obs : M→ₗ[ℂ]ℂ := Matrix.traceLinearMap K ℂ ℂ
  have zz := expGenerator_observable_eigen L obs 0 t
    (fun X => by change (L X).trace=_; simp [h]) X
  change (expGenerator L t X).trace = _ at zz
  simpa [obs] using zz

variable {I A : Type} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]
local notation "V" => (Σ _ : I,A)
local notation "Local" => Matrix A A ℂ→ₗ[ℂ]Matrix A A ℂ

theorem reversible_generator_induces_CPTP (q : I→I→ℝ) (G : I→I→Local) (D t : ℝ)
    (q0 : ∀ i j,0≤q i j) (qs : ∀ i j,q i j=q j i) (gu : ∀ i j,G i j 1=1)
    (gs : ∀ i j,hsAdjointChoi (J (G i j))=J (G j i)) (gp : ∀ i j,(J (G i j)).PosSemidef)
    (td : 0≤t) (big : (∑ i,(sourceExitRate q i)^2)/2≤D) :
    let L := reversibleJumpGenerator q G D
    let T := expGenerator L t
    T 1=1 ∧ (∀ X,(T X).trace=X.trace) ∧ (J T).PosSemidef := by
  let L := reversibleJumpGenerator q G D
  obtain ⟨one,trace⟩ := actual_reversible_generator_balance q G D qs gu gs
  refine ⟨expGenerator_unital L one t,expGenerator_trace_preserving L trace t,?_⟩
  have eu := expGenerator_Euler_choi_limit L (source_reversible_generator_HS q G D qs gs) t
  apply isClosed_literal_psd.mem_of_tendsto eu
  let N : ℕ := max 1 ⌈t*(D+1/2)⌉₊
  filter_upwards [eventually_ge_atTop N] with n hn
  have n1 : 0<n := by dsimp [N] at hn; omega
  have nR : 0<(n:ℝ) := by exact_mod_cast n1
  have ram : t*(D+1/2)≤(n:ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right 1 _).trans hn)
  have sm : (t/(n:ℝ))*(D+1/2)≤1 := by
    rw [div_mul_eq_mul_div]
    exact (div_le_iff₀ nR).mpr (by simpa using ram)
  apply mapPower0_choi_psd
  exact actual_reversible_Euler_CP q G D (t/(n:ℝ)) q0 gp (div_nonneg td nR.le) big sm

#print axioms reversible_generator_induces_CPTP
end
end LeanSuite.PPTSlot
