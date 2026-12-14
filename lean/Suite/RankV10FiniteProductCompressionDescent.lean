import Suite.RankV10ProductCompression

namespace PPTRank
set_option maxHeartbeats 1500000

variable {A B E E' : Type*}
variable [AddCommGroup A] [Module ℂ A] [FiniteDimensional ℂ A]
variable [AddCommGroup B] [Module ℂ B] [FiniteDimensional ℂ B]
variable [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
variable [NormedAddCommGroup E'] [InnerProductSpace ℂ E']

/-- A support-preserving strict compression on literal first subspaces. -/
def ActualSurplusDrop (C : A →ₗ[ℂ] B →ₗ[ℂ] E) (U W : Submodule ℂ A) : Prop :=
  W < U ∧ zeroFiber C W = ⊥ ∧ surplus C W + 1 ≤ surplus C U

/-- A finite record of actual strict subspace compressions. -/
inductive ActualCompressionChain (C : A →ₗ[ℂ] B →ₗ[ℂ] E) :
    ℕ → Submodule ℂ A → Submodule ℂ A → Prop
  | nil (U) : ActualCompressionChain C 0 U U
  | cons {n U V W} : ActualSurplusDrop C U V → ActualCompressionChain C n V W →
      ActualCompressionChain C (n+1) U W

/-- Termination is proved, not assumed: a maximal finite chain of genuine
support-preserving compressions ends at a state with no further such step.
This does not claim that terminal states have a particular surplus. -/
theorem actual_surplus_compression_chain_terminates
    (C : A →ₗ[ℂ] B →ₗ[ℂ] E) (U : Submodule ℂ A) (hU : zeroFiber C U = ⊥) :
    ∃ (k : ℕ) (W : Submodule ℂ A), ActualCompressionChain C k U W ∧ W ≤ U ∧
      zeroFiber C W = ⊥ ∧ surplus C W + k ≤ surplus C U ∧
      ∀ V, ¬ ActualSurplusDrop C W V := by
  classical
  suffices h : ∀ s (U : Submodule ℂ A), surplus C U = s → zeroFiber C U = ⊥ →
      ∃ (k : ℕ) (W : Submodule ℂ A), ActualCompressionChain C k U W ∧ W ≤ U ∧
        zeroFiber C W = ⊥ ∧ surplus C W + k ≤ surplus C U ∧
        ∀ V, ¬ ActualSurplusDrop C W V from h _ U rfl hU
  intro s
  induction s using Nat.strong_induction_on with
  | h s ih =>
    intro U hs hU
    by_cases hstep : ∃ V, ActualSurplusDrop C U V
    · obtain ⟨V,hV⟩ := hstep
      have hlt : surplus C V < s := by
        have hh := hV.2.2
        omega
      obtain ⟨k,W,hchain,hWV,hzero,hb,hterm⟩ := ih _ hlt V rfl hV.2.1
      refine ⟨k+1,W,ActualCompressionChain.cons hV hchain,hWV.trans hV.1.le,hzero,?_,hterm⟩
      have hh := hV.2.2
      omega
    · exact ⟨0,U,ActualCompressionChain.nil U,le_rfl,hU,by simp,fun V h => hstep ⟨V,h⟩⟩

/-- Initiate a nonempty finite descent from an actual nonzero product in
the original literal Gram range. The terminal compression is proper,
keeps full second support, and uses at most the original surplus steps. -/
theorem product_in_range_initiates_finite_surplus_descent
    {I J : Type*} [Fintype I] [Fintype J]
    (C : A →ₗ[ℂ] B →ₗ[ℂ] E) (Cp : A → B → E')
    (g : CrossGram (fun a b => C a b) Cp)
    (e : Basis I ℂ A) (f : Basis J ℂ B)
    (x : I → ℂ) (y : J → ℂ)
    (hn : (fun ij : I × J => x ij.1 * y ij.2) ≠ 0)
    (hr : (fun ij : I × J => x ij.1 * y ij.2) ∈
      LinearMap.range (actualGramMatrix (fun ij : I × J => C (e ij.1) (f ij.2))).mulVecLin)
    (hfull : gramSpan C ⊤ ⊤ = ⊤)
    (htwo : ∀ b : B, b ≠ 0 → 2 ≤ Module.finrank ℂ (LinearMap.range (C.flip b))) :
    ∃ (k : ℕ) (W : Submodule ℂ A), 1 ≤ k ∧ ActualCompressionChain C k ⊤ W ∧
      W < ⊤ ∧ zeroFiber C W = ⊥ ∧ surplus C W + k ≤ surplus C ⊤ ∧
      ∀ V, ¬ ActualSurplusDrop C W V := by
  obtain ⟨lam,hlam,hz,hd⟩ := product_in_range_compresses_PPT_surplus C Cp g e f x y hn hr hfull htwo
  let U := LinearMap.ker lam
  have hlt : U < ⊤ :=
    lt_of_le_of_ne le_top (fun h => hlam (LinearMap.ker_eq_top.mp h))
  have hstep : ActualSurplusDrop C ⊤ U := ⟨hlt,hz,hd⟩
  obtain ⟨k,W,hchain,hWU,hzero,hb,hterm⟩ := actual_surplus_compression_chain_terminates C U hz
  refine ⟨k+1,W,by omega,ActualCompressionChain.cons hstep hchain,
    hWU.trans_lt hlt,hzero,?_,hterm⟩
  change surplus C U + 1 ≤ surplus C ⊤ at hd
  omega

#print axioms actual_surplus_compression_chain_terminates
#print axioms product_in_range_initiates_finite_surplus_descent
end PPTRank
