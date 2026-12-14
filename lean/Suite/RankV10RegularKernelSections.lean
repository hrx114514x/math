import Suite.RankV10CyclicFiberRegularFactor

namespace PPTRank
open Filter
open scoped Topology
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000
variable {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

theorem regular_kernel_differentiable_section (Ψ : V→L[ℂ]V→L[ℂ]E)
    (S : E→L[ℂ]V) (p h v : V) (U : IsUnit (cyclicPerturbedSlice Ψ S p))
    (v0 : Ψ p v=0) :
    ∃ (s : ℂ→V) (d : V), s 0=v ∧ HasDerivAt s d 0 ∧
      ((fun t : ℂ=>Ψ (p+t•h) (s t)) =ᶠ[𝓝 0] fun _=>0) ∧
      ∀ᶠ t : ℂ in 𝓝 0,Function.Surjective (Ψ (p+t•h)) := by
  let R := cyclicCanonicalRight Ψ S
  let sec (t : ℂ) := v-R (p+t•h) (Ψ (p+t•h) v)
  have sec0 : sec 0=v := by simp [sec,v0]
  have rr : DifferentiableAt ℂ (fun t : ℂ=>R (p+t•h)) (0:ℂ) := by
    have outer : DifferentiableAt ℂ R (p+(0:ℂ)•h) := by
      simpa only [zero_smul,add_zero] using cyclic_canonical_right_differentiable Ψ S p U
    exact DifferentiableAt.comp (g:=R) (f:=fun t : ℂ=>p+t•h) 0 outer
      (cyclic_fiber_analytic_path_slope p h).differentiableAt
  have qq : DifferentiableAt ℂ (fun t : ℂ=>Ψ (p+t•h) v) (0:ℂ) :=
    ((Ψ.flip v).hasFDerivAt.comp_hasDerivAt 0 (cyclic_fiber_analytic_path_slope p h)).differentiableAt
  have D : DifferentiableAt ℂ sec 0 := (differentiableAt_const v).sub (rr.clm_apply qq)
  have CL := (cyclic_fiber_analytic_path_slope p h).continuousAt
  change Tendsto (fun t : ℂ=>p+t•h) (𝓝 0) (𝓝 (p+(0:ℂ)•h)) at CL
  simp only [zero_smul,add_zero] at CL
  have J := CL.eventually (cyclic_canonical_right_unit_near Ψ S p U)
  refine ⟨sec,deriv sec 0,sec0,D.hasDerivAt,?_,?_⟩
  · refine J.mono fun t k=>?_
    change Ψ (p+t•h) (v-R (p+t•h) (Ψ (p+t•h) v))=0
    rw [map_sub,cyclic_canonical_right_exact Ψ S _ k,sub_self]
  · exact J.mono (fun t k z=>⟨R (p+t•h) z,cyclic_canonical_right_exact Ψ S _ k z⟩)

def regularKernelAction (Ψ : V→L[ℂ]V→L[ℂ]E) (S : E→L[ℂ]V) (s : V) : Module.End ℂ E :=
  ((Ψ s).comp S).toLinearMap

theorem regular_kernel_action_factor (Ψ : V→L[ℂ]V→L[ℂ]E)
    (p : V) (S : E→L[ℂ]V) (I : (Ψ p).comp S=1)
    (iso : ∀ s t,Ψ p s=0→Ψ p t=0→Ψ s t=0)
    (s v : V) (sv : Ψ p s=0) :
    Ψ s v=regularKernelAction Ψ S s (Ψ p v) := by
  have rs (e : E) : Ψ p (S e)=e := congrArg (fun F : E→L[ℂ]E=>F e) I
  have K : Ψ p (v-S (Ψ p v))=0 := by rw [map_sub,rs,sub_self]
  have E := iso s (v-S (Ψ p v)) sv K
  rw [map_sub,sub_eq_zero] at E
  exact E

/-- Genuine commuting operators at a regular pivot, obtained by
moving both true kernel sections and differentiating isotropy. The
source's preceding fibre-isotropy theorem is the explicit premise. -/
theorem regular_kernel_actions_commute (Ψ : V→L[ℂ]V→L[ℂ]E) (alt : ∀ v,Ψ v v=0)
    (p : V) (S : E→L[ℂ]V) (I : (Ψ p).comp S=1)
    (isotropic : ∀ q,Function.Surjective (Ψ q)→∀ s t,Ψ q s=0→Ψ q t=0→Ψ s t=0)
    (s t : V) (s0 : Ψ p s=0) (t0 : Ψ p t=0) :
    Commute (regularKernelAction Ψ S s) (regularKernelAction Ψ S t) := by
  have U : IsUnit (cyclicPerturbedSlice Ψ S p) := by
    rw [show cyclicPerturbedSlice Ψ S p=1 from I]
    exact isUnit_one
  have surj : Function.Surjective (Ψ p) := fun e=>⟨S e,congrArg (fun F : E→L[ℂ]E=>F e) I⟩
  have Fs := regular_kernel_action_factor Ψ p S I (isotropic p surj) s
  have Ft := regular_kernel_action_factor Ψ p S I (isotropic p surj) t
  apply LinearMap.ext
  intro e
  obtain ⟨h,rfl⟩:=surj e
  obtain ⟨a,da,A,ha,KA,L⟩:=regular_kernel_differentiable_section Ψ S p h s U s0
  obtain ⟨b,db,B,hb,KB,M⟩:=regular_kernel_differentiable_section Ψ S p h t U t0
  have d1 : Ψ p da=regularKernelAction Ψ S s (Ψ p h) :=
    cyclic_fiber_derivative_kernel_identity Ψ alt p h da a ha KA _ (fun v=>by rw [A,Fs _ s0])
  have d2 : Ψ p db=regularKernelAction Ψ S t (Ψ p h) :=
    cyclic_fiber_derivative_kernel_identity Ψ alt p h db b hb KB _ (fun v=>by rw [B,Ft _ t0])
  have eq : (fun τ : ℂ=>Ψ (a τ) (b τ))=ᶠ[𝓝 0] fun _=>0 := by
    filter_upwards [KA,KB,L] with τ ka kb H
    exact isotropic _ H _ _ ka kb
  have hl : HasDerivAt (fun τ=>Ψ (a τ)) (Ψ da) 0 :=
    Ψ.hasFDerivAt.comp_hasDerivAt 0 ha
  have Z := ((hl.clm_apply hb).congr_of_eventuallyEq eq.symm).unique (hasDerivAt_const 0 (0:E))
  rw [A,B] at Z
  have antis : Ψ da t= -Ψ t da := by
    have h := alt (t+da)
    simp only [map_add,ContinuousLinearMap.add_apply,alt,zero_add,add_zero] at h
    exact eq_neg_of_add_eq_zero_left h
  rw [antis,Ft _ t0,Fs _ s0,d1,d2,neg_add_eq_sub] at Z
  exact sub_eq_zero.mp Z

#print axioms regular_kernel_actions_commute
end
end PPTRank
