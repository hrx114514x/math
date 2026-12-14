import Suite.RankV10AnalyticPolarization
import Suite.RankGram
import Mathlib.LinearAlgebra.Dual.Lemmas

open Filter
open scoped Topology
namespace PPTRank
set_option maxHeartbeats 1800000

/-- Vanishing of primed outputs on independent local chart points
produces an actual product rectangle of zeros after taking both
complex linear spans, by paired zeros and two span inductions. -/
theorem crossed_chart_zero_extends_to_span_rectangle
    {A B F F' S : Type*} [AddCommGroup A] [Module ℂ A]
    [AddCommGroup B] [Module ℂ B]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [NormedAddCommGroup F'] [InnerProductSpace ℂ F']
    (C : A →ₗ[ℂ] B →ₗ[ℂ] F) (Cp : A → B → F')
    (g : CrossGram (fun a b => C a b) Cp)
    (x : S → A) (y : S → B)
    (offDiag : ∀ s t, Cp (x s) (y t) = 0) :
    ∀ a ∈ Submodule.span ℂ (Set.range x),
      ∀ b ∈ Submodule.span ℂ (Set.range y), C a b = 0 ∧ Cp a b = 0 := by
  have old (s t : S) : C (x s) (y t) = 0 := (paired_zeros g _ _).mpr (offDiag s t)
  have hx (s : S) (b : B) (hb : b ∈ Submodule.span ℂ (Set.range y)) : C (x s) b = 0 := by
    induction hb using Submodule.span_induction with
    | mem b hb => obtain ⟨t,rfl⟩ := hb; exact old s t
    | zero => simp
    | add b c hb hc ihb ihc => simp [map_add,ihb,ihc]
    | smul c b hb ih => simp [map_smul,ih]
  intro a ha b hb
  have hz : C a b = 0 := by
    induction ha using Submodule.span_induction with
    | mem a ha => obtain ⟨s,rfl⟩ := ha; exact hx s b hb
    | zero => simp
    | add a c ha hc iha ihc => simp [map_add,iha,ihc]
    | smul c a ha ih => simp [map_smul,ih]
  exact ⟨hz,(paired_zeros g a b).mp hz⟩

/-- Genuine local analytic rectangle implication. Given convergent
radial expansions on the diagonal and a convergent independent mixed
expansion with the SAME polynomial coefficients in the two sets of
chart variables, diagonal vanishing forces the full span rectangle.
The existence of these expansions for a general holomorphic chart
and passage from one local chart to an algebraic component are not
assumed proved by this theorem. -/
theorem analytic_mixed_chart_expansions_give_zero_rectangle
    {A B F F' S σ : Type*} [Fintype σ]
    [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [NormedAddCommGroup F'] [InnerProductSpace ℂ F']
    (C : A →ₗ[ℂ] B →ₗ[ℂ] F) (Cp : A → B → F')
    (g : CrossGram (fun a b => C a b) Cp)
    (x : S → A) (y : S → B) (p : S → σ → ℂ)
    (P : (F' →ₗ[ℂ] ℂ) → ℕ → MvPolynomial (σ × Bool) ℂ)
    (f : (F' →ₗ[ℂ] ℂ) → (σ → ℂ) → ℝ → ℂ)
    (series : ∀ l z, HasFPowerSeriesAt (f l z) (conjugate_radial_series (P l) z) 0)
    (vanish : ∀ l z, f l z =ᶠ[𝓝 0] 0)
    (mixed : ∀ (l : F' →ₗ[ℂ] ℂ) s t,
      HasSum (fun k => MvPolynomial.eval (fun i => if i.2 then p t i.1 else star (p s i.1))
        (P l k)) (l (Cp (x s) (y t)))) :
    ∀ a ∈ Submodule.span ℂ (Set.range x),
      ∀ b ∈ Submodule.span ℂ (Set.range y), C a b = 0 ∧ Cp a b = 0 := by
  apply crossed_chart_zero_extends_to_span_rectangle C Cp g x y
  intro s t
  apply (Module.forall_dual_apply_eq_zero_iff (K := ℂ) (Cp (x s) (y t))).mp
  intro l
  have hz : ∀ k, P l k = 0 :=
    analytic_conjugate_radial_polarization (P l) (f l) (series l) (vanish l)
  have hm := mixed l s t
  simp only [hz,map_zero] at hm
  exact hm.unique (by simpa using (hasSum_zero : HasSum (fun _ : ℕ => (0:ℂ)) 0))

#print axioms crossed_chart_zero_extends_to_span_rectangle
#print axioms analytic_mixed_chart_expansions_give_zero_rectangle
end PPTRank
