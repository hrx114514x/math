import Suite.RankV10CyclicFiberDifferential

namespace PPTRank
open Filter
open scoped Topology
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
variable {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem cyclic_fiber_derivative_kernel_identity
    (Ψ : V→L[ℂ]V→L[ℂ]E) (alt : ∀ v,Ψ v v=0)
    (p h d : V) (s : ℂ→V) (Hs : HasDerivAt s d 0)
    (K : (fun t : ℂ=>Ψ (p+t•h) (s t)) =ᶠ[𝓝 0] fun _=>0)
    (T : Module.End ℂ E) (A : ∀ v,Ψ (s 0) v=T (Ψ p v)) :
    Ψ p d=T (Ψ p h) := by
  have line : HasDerivAt (fun t : ℂ=>Ψ (p+t•h)) (Ψ h) 0 :=
    Ψ.hasFDerivAt.comp_hasDerivAt 0 (cyclic_fiber_analytic_path_slope p h)
  have deriv := line.clm_apply Hs
  have Z := (deriv.congr_of_eventuallyEq K.symm).unique (hasDerivAt_const 0 (0:E))
  simp only [zero_smul,add_zero] at Z
  have S := alt (h+s 0)
  simp only [map_add,ContinuousLinearMap.add_apply,alt,zero_add,add_zero] at S
  have M : Ψ h (s 0)= -(T (Ψ p h)) := by
    rw [A h] at S
    rw [add_comm] at S
    exact eq_neg_of_add_eq_zero_left S
  rw [M,neg_add_eq_sub] at Z
  exact sub_eq_zero.mp Z

def cyclicLocalResidual (Ψ : V→L[ℂ]V→L[ℂ]E) (Q : V→L[ℂ]V→L[ℂ]ℂ)
    (w₀ : E→L[ℂ]ℂ) : V→ₗ[ℂ]V→ₗ[ℂ]ℂ where
  toFun x := (Q x - w₀.comp (Ψ x)).toLinearMap
  map_add' x y := by
    apply LinearMap.ext
    intro v
    change Q (x+y) v-w₀ (Ψ (x+y) v)=
      (Q x v-w₀ (Ψ x v))+(Q y v-w₀ (Ψ y v))
    simp only [map_add,ContinuousLinearMap.add_apply]
    ring
  map_smul' a x := by
    apply LinearMap.ext
    intro v
    change Q (a•x) v-w₀ (Ψ (a•x) v)=a*(Q x v-w₀ (Ψ x v))
    simp only [map_smul,ContinuousLinearMap.smul_apply,smul_eq_mul]
    ring

/-- Actual analytic completion of the cyclic-fibre local step once
the genuine regular coefficient factor and kernel sections are
available. The differentiated equations are derived, not assumed. -/
theorem cyclic_fiber_from_actual_regular_sections
    (Ψ : V→L[ℂ]V→L[ℂ]E) (Q : V→L[ℂ]V→L[ℂ]ℂ)
    (altΨ : ∀ v,Ψ v v=0) (altQ : ∀ v,Q v v=0)
    (p : V) (ls : Function.Surjective (Ψ p))
    (G : Set (Module.End ℂ E)) (comm : ∀ P∈G,∀ T∈G,Commute P T)
    (w₀ : E→L[ℂ]ℂ)
    (W : V→ℂ→E→L[ℂ]ℂ) (DW : V→L[ℂ]E→L[ℂ]ℂ)
    (W0 : ∀ h,W h 0=w₀) (Wh : ∀ h,HasDerivAt (W h) (DW h) 0)
    (localFirst : ∀ h v,(fun t : ℂ=>Q (p+t•h) v)=ᶠ[𝓝 0] fun t=>W h t (Ψ (p+t•h) v))
    (sections : ∀ P∈G,∀ h,∃ (s : ℂ→V) (d : V),
      HasDerivAt s d 0 ∧
      ((fun t : ℂ=>Ψ (p+t•h) (s t))=ᶠ[𝓝 0] fun _=>0) ∧
      (∀ v,Ψ (s 0) v=P (Ψ p v)) ∧
      ∀ v,(fun t : ℂ=>Q (s t) v)=ᶠ[𝓝 0] fun t=>W h t (Ψ (s t) v))
    (x₀ : E)
    (cyclic : Submodule.span ℂ ((fun T : Module.End ℂ E=>T x₀) '' (Algebra.adjoin ℂ G : Set _))=⊤) :
    ∀ h v,Q h v=w₀ (Ψ h v) := by
  let F := cyclicLocalResidual Ψ Q w₀
  let D : V→ₗ[ℂ]E→ₗ[ℂ]ℂ :=
    { toFun := fun h=>(DW h).toLinearMap
      map_add' := by intro x y; ext z; simp
      map_smul' := by intro a x; ext z; simp }
  have alt (v : V) : F v v=0 := by
    change Q v v-w₀ (Ψ v v)=0
    simp [altQ,altΨ]
  have first (h v : V) : F h v = D h ((Ψ p).toLinearMap v) := by
    change Q h v-w₀ (Ψ h v)=DW h (Ψ p v)
    simpa only [W0 h] using cyclic_fiber_actual_first_differential Ψ Q p h v (W h) (DW h) (Wh h)
      (localFirst h v)
  have sec (P : Module.End ℂ E) (Pg : P∈G) (h : V) :
      ∃ s : V,Ψ p s=P (Ψ p h) ∧ ∀ v,F s v=D h (P (Ψ p v)) := by
    obtain ⟨s,d,Hd,ker,rho,loc⟩:=sections P Pg h
    refine ⟨d,cyclic_fiber_derivative_kernel_identity Ψ altΨ p h d s Hd ker P rho,?_⟩
    intro v
    change Q d v-w₀ (Ψ d v)=DW h (P (Ψ p v))
    simpa only [W0 h,rho v] using cyclic_fiber_actual_second_differential Ψ Q v d s Hd (W h) (DW h)
      (Wh h) (loc v)
  have eq := cyclic_fiber_first_second_identities_force_factor (Ψ p).toLinearMap
    ls F D alt first G comm sec x₀ cyclic
  intro h v
  have z := congrArg (fun M : V→ₗ[ℂ]V→ₗ[ℂ]ℂ=>M h v) eq
  change Q h v-w₀ (Ψ h v)=0 at z
  exact sub_eq_zero.mp z

#print axioms cyclic_fiber_from_actual_regular_sections
end
end PPTRank
