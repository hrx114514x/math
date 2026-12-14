import Suite.PPTV24GrowingSeedAllNonzeroGerms

namespace LeanSuite.PPTSlot
open Filter Matrix
open scoped Topology Matrix
noncomputable section
set_option maxHeartbeats 1500000
variable {B I : Type} [Fintype B] [LinearOrder B] [Fintype I] [DecidableEq I]
local notation "E" => ℂ × ℂ × ℂ × (B→ℂ)
local notation "F" => (Sym2 B→E)
local notation "P" => (B→ℂ) × ℂ

/-- Literal affine-chart monomial measurements. For the degree-j
Veronese chart the exponent list is the affine monomials of degree ≤j. -/
def seedFamilyMonomialDet (ex : I → ℕ × ℕ) (q : I→Sym2 B) (Y : F) : ℂ :=
  (Matrix.of fun i j =>
    (Y (q j)).2.1 ^ (ex i).1 * (Y (q j)).2.2.1 ^ (ex i).2).det

theorem seed_monomial_det_analytic (ex : I → ℕ × ℕ) (q : I→Sym2 B) (Y : F) :
    AnalyticAt ℂ (seedFamilyMonomialDet ex q) Y := by
  apply seed_analyticAt_matrix_determinant
  intro i j
  let p : F→L[ℂ]E := ContinuousLinearMap.proj (q j)
  let a : F→L[ℂ]ℂ := (ContinuousLinearMap.fst ℂ ℂ _).comp
    ((ContinuousLinearMap.snd ℂ ℂ _).comp p)
  let t : F→L[ℂ]ℂ := (ContinuousLinearMap.fst ℂ ℂ _).comp
    ((ContinuousLinearMap.snd ℂ ℂ _).comp ((ContinuousLinearMap.snd ℂ ℂ _).comp p))
  exact ((a.analyticAt Y).pow _).mul ((t.analyticAt Y).pow _)

theorem seed_monomial_det_gauge_invariant (ex : I → ℕ × ℕ) (q : I→Sym2 B) :
    seedTestGaugeInvariant (seedFamilyMonomialDet ex q) := by
  intro G H a c e _
  have Eeq : (seedFamilyMonomialDet ex q ∘ H) =ᶠ[𝓝 a] (seedFamilyMonomialDet ex q ∘ G) := by
    filter_upwards [e] with x hx
    simp only [Function.comp_apply,seedFamilyMonomialDet]
    congr 1
    ext i j
    simp only [Matrix.of_apply,(hx (q j)).1,(hx (q j)).2.1]
  exact ⟨fun h=>Eeq.symm.trans h,fun h=>Eeq.trans h⟩

/-- The genuine monodromy swaps transport every monomial determinant of
a fixed shape, once one exact base minor has been shown nonzero. No
spanning assumption is built into the permitted exponent lists. -/
theorem seed_all_monomial_minors_nonzero_germs
    (d : B→ℝ) (dp : ∀ k,0<d k) (dh : Function.Injective d) (i₀ : B)
    (K : P→F) (KG : seedHFamilyGerm (fun k=>(d k:ℂ)) seedSymInf
      (seedBaseRates d) (fun Q=>seedHzeroLabeledLift d i₀ Q (d i₀:ℂ)) K)
    (ex : I → ℕ × ℕ) (q₀ : I↪Sym2 B)
    (base : seedFamilyMonomialDet ex q₀ (fun Q=>seedHzeroLabeledLift d i₀ Q (d i₀:ℂ))≠0) :
    ∀ q : I↪Sym2 B, ¬seedFamilyMonomialDet ex q∘K =ᶠ[𝓝 (seedBaseRates d)] 0 := by
  let Q (q : I↪Sym2 B) := ¬seedFamilyMonomialDet ex q∘K =ᶠ[𝓝 (seedBaseRates d)] 0
  have q0 : Q q₀ := by
    intro e
    have z := e.self_of_nhds
    change seedFamilyMonomialDet ex q₀ (K (seedBaseRates d))=0 at z
    rw [KG.2.1] at z
    exact base z
  apply seed_singleton_pair_moves_all_injective_tests Q q₀ q0
  intro i j ij q
  have h := seed_source_base_analytic_transposition d dp dh i j i₀ ij K KG
    (seedFamilyMonomialDet ex q) (seed_monomial_det_analytic ex q)
    (seed_monomial_det_gauge_invariant ex q)
  exact not_congr h.symm

#print axioms seed_all_monomial_minors_nonzero_germs
end
end LeanSuite.PPTSlot
