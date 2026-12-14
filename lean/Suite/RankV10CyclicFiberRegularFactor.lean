import Suite.RankV10CyclicFiberActualLocal
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Analysis.Calculus.FDeriv.Mul

namespace PPTRank
open Filter
open scoped Topology
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
variable {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

def cyclicPerturbedSlice (Ψ : V→L[ℂ]V→L[ℂ]E) (S : E→L[ℂ]V) (q : V) : E→L[ℂ]E :=
  (Ψ q).comp S

def cyclicCanonicalRight (Ψ : V→L[ℂ]V→L[ℂ]E) (S : E→L[ℂ]V) (q : V) : E→L[ℂ]V :=
  S.comp (Ring.inverse (cyclicPerturbedSlice Ψ S q))

theorem cyclic_canonical_right_exact (Ψ : V→L[ℂ]V→L[ℂ]E)
    (S : E→L[ℂ]V) (q : V) (h : IsUnit (cyclicPerturbedSlice Ψ S q)) (e : E) :
    Ψ q (cyclicCanonicalRight Ψ S q e)=e := by
  have H := Ring.mul_inverse_cancel (cyclicPerturbedSlice Ψ S q) h
  exact congrArg (fun F : E→L[ℂ]E=>F e) H

theorem cyclic_canonical_right_differentiable (Ψ : V→L[ℂ]V→L[ℂ]E)
    (S : E→L[ℂ]V) (q : V) (h : IsUnit (cyclicPerturbedSlice Ψ S q)) :
    DifferentiableAt ℂ (cyclicCanonicalRight Ψ S) q := by
  unfold cyclicCanonicalRight
  refine (differentiableAt_const S).clm_comp (DifferentiableAt.inverse ?_ h)
  unfold cyclicPerturbedSlice
  exact Ψ.differentiableAt.clm_comp (differentiableAt_const S)

theorem cyclic_canonical_right_unit_near (Ψ : V→L[ℂ]V→L[ℂ]E)
    (S : E→L[ℂ]V) (q : V) (h : IsUnit (cyclicPerturbedSlice Ψ S q)) :
    ∀ᶠ x in 𝓝 q,IsUnit (cyclicPerturbedSlice Ψ S x) := by
  have C : ContinuousAt (cyclicPerturbedSlice Ψ S) q := by
    unfold cyclicPerturbedSlice
    exact (Ψ.differentiableAt.clm_comp (differentiableAt_const S)).continuousAt
  exact C (Units.isOpen.mem_nhds h)

/-- In the regular cyclic situation, vanishing on the regular
linearized fibres is sufficient. The moving sections and derivative
of the locally determined coefficient map are constructed from the
actual slice by inversion near the identity. -/
theorem cyclic_fiber_from_regular_kernel_factor [FiniteDimensional ℂ E]
    (Ψ : V→L[ℂ]V→L[ℂ]E) (Q : V→L[ℂ]V→L[ℂ]ℂ)
    (altΨ : ∀ v,Ψ v v=0) (altQ : ∀ v,Q v v=0)
    (p : V) (ls : Function.Surjective (Ψ p))
    (criterion : ∀ q,Function.Surjective (Ψ q)→∀ v,Ψ q v=0→Q q v=0)
    (G : Set (Module.End ℂ E)) (comm : ∀ P∈G,∀ T∈G,Commute P T)
    (generators : ∀ P∈G,∃ s : V,Ψ p s=0 ∧ ∀ v,Ψ s v=P (Ψ p v))
    (x₀ : E)
    (cyclic : Submodule.span ℂ ((fun T : Module.End ℂ E=>T x₀) '' (Algebra.adjoin ℂ G : Set _))=⊤) :
    ∃ w : E→L[ℂ]ℂ,∀ u v,Q u v=w (Ψ u v) := by
  obtain ⟨S,SS⟩:=(Ψ p).exists_right_inverse_of_surjective (LinearMap.range_eq_top.mpr ls)
  have U : IsUnit (cyclicPerturbedSlice Ψ S p) := by
    rw [show cyclicPerturbedSlice Ψ S p=1 from SS]
    exact isUnit_one
  let R := cyclicCanonicalRight Ψ S
  let w (q : V) := (Q q).comp (R q)
  have diff (q : V) (h : IsUnit (cyclicPerturbedSlice Ψ S q)) : DifferentiableAt ℂ w q :=
    Q.differentiableAt.clm_comp (cyclic_canonical_right_differentiable Ψ S q h)
  have near (q : V) (h : IsUnit (cyclicPerturbedSlice Ψ S q)) :
      ∀ᶠ x in 𝓝 q,IsUnit (cyclicPerturbedSlice Ψ S x) :=
    cyclic_canonical_right_unit_near Ψ S q h
  have localQ (q : V) (h : IsUnit (cyclicPerturbedSlice Ψ S q)) (v : V) :
      Q q v=w q (Ψ q v) := by
    have J (z : E) : Ψ q (R q z)=z := cyclic_canonical_right_exact Ψ S q h z
    have surj : Function.Surjective (Ψ q) := fun e=>⟨R q e,J e⟩
    have D := criterion q surj (v-R q (Ψ q v)) (by rw [map_sub,J,sub_self])
    rw [map_sub,sub_eq_zero] at D
    exact D
  have lineWeak (q h : V) : Tendsto (fun t : ℂ=>q+t•h) (𝓝 0) (𝓝 q) := by
    have C := (cyclic_fiber_analytic_path_slope q h).continuousAt
    change Tendsto (fun t : ℂ=>q+t•h) (𝓝 0) (𝓝 (q+(0:ℂ)•h)) at C
    simpa only [zero_smul,add_zero] using C
  have Dline (q h : V) (u : IsUnit (cyclicPerturbedSlice Ψ S q)) :
      HasDerivAt (fun t : ℂ=>w (q+t•h)) (fderiv ℂ w q h) 0 := by
    have outer : HasFDerivAt w (fderiv ℂ w q) (q+(0:ℂ)•h) := by
      simpa only [zero_smul,add_zero] using (diff q u).hasFDerivAt
    exact outer.comp_hasDerivAt 0 (cyclic_fiber_analytic_path_slope q h)
  have firstAt (q : V) (u : IsUnit (cyclicPerturbedSlice Ψ S q)) (h v : V) :
      Q h v-w q (Ψ h v)=fderiv ℂ w q h (Ψ q v) := by
    have B : (fun t : ℂ=>Q (q+t•h) v)=ᶠ[𝓝 0] fun t=>w (q+t•h) (Ψ (q+t•h) v) :=
      ((lineWeak q h).eventually (near q u)).mono (fun t T=>localQ _ T v)
    simpa only [zero_smul,add_zero] using cyclic_fiber_actual_first_differential Ψ Q q h v
      (fun t=>w (q+t•h)) (fderiv ℂ w q h) (Dline q h u) B
  have residualOnKernel (q : V) (u : IsUnit (cyclicPerturbedSlice Ψ S q))
      (s v : V) (ker : Ψ q s=0) : Q s v=w q (Ψ s v) := by
    have A := firstAt q u v s
    rw [ker,map_zero,sub_eq_zero] at A
    have H1 := altQ (s+v)
    have H2 := altΨ (s+v)
    simp only [map_add,ContinuousLinearMap.add_apply,altQ,altΨ,zero_add,add_zero] at H1 H2
    have z1 : Q s v= -Q v s := by
      rw [add_comm] at H1
      exact eq_neg_of_add_eq_zero_left H1
    have z2 : Ψ s v= -Ψ v s := by
      rw [add_comm] at H2
      exact eq_neg_of_add_eq_zero_left H2
    rw [z1,z2,map_neg,A]
  let W (h : V) (t : ℂ) := w (p+t•h)
  let DW := fderiv ℂ w p
  refine ⟨w p,cyclic_fiber_from_actual_regular_sections Ψ Q altΨ altQ p ls G comm (w p)
    W DW (fun h=>by simp [W]) (fun h=>Dline p h U)
    (fun h v=>((lineWeak p h).eventually (near p U)).mono (fun t T=>localQ _ T v)) ?_ x₀ cyclic⟩
  intro P Pg h
  obtain ⟨s,ker,Sg⟩:=generators P Pg
  let sec (t : ℂ) := s-R (p+t•h) (Ψ (p+t•h) s)
  have sec0 : sec 0=s := by simp [sec,ker]
  have rr : DifferentiableAt ℂ (fun t : ℂ=>R (p+t•h)) (0:ℂ) := by
    have outer : DifferentiableAt ℂ R (p+(0:ℂ)•h) := by
      simpa only [zero_smul,add_zero] using cyclic_canonical_right_differentiable Ψ S p U
    exact DifferentiableAt.comp (g:=R) (f:=fun t : ℂ=>p+t•h) 0 outer
      (cyclic_fiber_analytic_path_slope p h).differentiableAt
  have qq : DifferentiableAt ℂ (fun t : ℂ=>Ψ (p+t•h) s) (0:ℂ) :=
    ((Ψ.flip s).hasFDerivAt.comp_hasDerivAt 0 (cyclic_fiber_analytic_path_slope p h)).differentiableAt
  have sd : DifferentiableAt ℂ sec 0 := (differentiableAt_const s).sub (rr.clm_apply qq)
  have kernel (t : ℂ) (ut : IsUnit (cyclicPerturbedSlice Ψ S (p+t•h))) :
      Ψ (p+t•h) (sec t)=0 := by
    change Ψ (p+t•h) (s-R (p+t•h) (Ψ (p+t•h) s))=0
    rw [map_sub,cyclic_canonical_right_exact Ψ S _ ut,sub_self]
  have N := (lineWeak p h).eventually (near p U)
  exact ⟨sec,deriv sec 0,sd.hasDerivAt,N.mono (fun t u=>kernel t u),
    fun v=>sec0.symm ▸ Sg v,fun v=>N.mono (fun t u=>residualOnKernel _ u _ v (kernel t u))⟩

#print axioms cyclic_fiber_from_regular_kernel_factor
end
end PPTRank
