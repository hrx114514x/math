import Suite.RankV10NormalCurveIncidence
import Suite.RankV10ActualSharedAxisHyperplane
namespace PPTRank
open scoped InnerProductSpace
set_option maxHeartbeats 2200000
/-- Identical actual projected normal lines force equality of their
rational normal parameters. Hence the corresponding actual old labels
are collinear, not merely equal in a formal direction list. -/
theorem actual_normal_curve_line_coincidence_implies_first_collinearity
    {A E : Type*} [AddCommGroup A] [Module ℂ A]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    {k : ℕ} (hk : 0<k) (w : Fin (k+1) → E) (hw : LinearIndependent ℂ w)
    (u v d x y : A) (p q a b c e : ℂ)
    (hb : b≠0)
    (hx : x=a • u+b • (v+p • d)) (hy : y=c • u+e • (v+q • d))
    (U X Y : Submodule ℂ E)
    (hX : projectedGramSubspace U X=Submodule.span ℂ {normalCurve w p})
    (hY : projectedGramSubspace U Y=Submodule.span ℂ {normalCurve w q})
    (heq : projectedGramSubspace U X=projectedGramSubspace U Y) :
    y ∈ Submodule.span ℂ ({u,x}:Set A) := by
  have H : normalCurve w p ∈ Submodule.span ℂ {normalCurve w q} := by
    rw [←hY,←heq,hX]
    exact Submodule.subset_span (by simp)
  obtain ⟨s,hs⟩ := Submodule.mem_span_singleton.mp H
  have hpq := actual_normal_curve_proportional_forces_parameter_eq hk w hw p q s hs.symm
  subst q
  let S := Submodule.span ℂ ({u,x}:Set A)
  have hu : u∈S := Submodule.subset_span (by simp)
  have hxx : x∈S := Submodule.subset_span (by simp)
  have hd : b • (v+p • d) ∈ S := by
    have D : b • (v+p • d)=x-a • u := by rw [hx,add_sub_cancel_left]
    rw [D]
    exact S.sub_mem hxx (S.smul_mem a hu)
  rw [hy]
  exact S.add_mem (S.smul_mem c hu) (S.smul_mem e ((Submodule.smul_mem_iff _ hb).mp hd))
#print axioms actual_normal_curve_line_coincidence_implies_first_collinearity
end PPTRank

