import Suite.MatroidV10SparseCopyLift
import Suite.MatroidV10SparseCopyRank
open scoped BigOperators
namespace MatroidBounds
noncomputable section
variable {E I V : Type} [Fintype E] [Fintype I] [Fintype V]
  [DecidableEq E] [DecidableEq I] [DecidableEq V]

/-- Passing to the genuine positive-mass copy ground set preserves
each label and each resolved slot marginal. -/
theorem sparse_positive_copy_marginals
    (w : E × (I → V) → ℝ) (x : E → ℝ) (mass : E → I → V → ℝ)
    (hw : ∀ a,0≤w a)
    (hRow : ∀ e,(∑ a : I → V,w (e,a))=x e)
    (hMarg : ∀ e i v,(∑ a : I → V,if a i=v then w (e,a) else 0)=mass e i v) :
    let F := {a : E × (I → V) // 0<w a}
    let y (f : F) := w f.val
    (∀ e,rankLoad y (Finset.univ.filter (fun f => f.val.1=e))=x e) ∧
    (∀ i v,rankLoad y (Finset.univ.filter (fun f => f.val.2 i=v))=∑ e : E,mass e i v) := by
  classical
  dsimp only
  let F := {a : E × (I → V) // 0<w a}
  have hFull (P : E × (I → V) → Prop) [DecidablePred P] :
      (∑ a : F,if P a.val then w a.val else 0) =
      ∑ a : E × (I → V),if P a then w a else 0 := by
    have hView : (Finset.univ : Finset F) =
        (Finset.univ : Finset (E × (I → V))).subtype (fun a => 0<w a) := by
      ext a
      simp
    rw [hView,Finset.sum_subtype_eq_sum_filter (fun a : E × (I → V) => if P a then w a else 0),Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro a _
    by_cases h : 0<w a
    · simp [h]
    · have hZero : w a=0 := le_antisymm (le_of_not_gt h) (hw a)
      simp [h,hZero]
  constructor
  · intro e
    unfold rankLoad
    rw [Finset.sum_filter]
    trans (∑ a : E × (I → V), if a.1=e then w a else 0)
    · exact hFull (fun a => a.1=e)
    rw [Fintype.sum_prod_type]
    have hTerm (f : E) :
       (∑ a : I → V,if f=e then w (f,a) else 0) = if f=e then x e else 0 := by
      by_cases h : f=e
      · subst f; simp [hRow e]
      · simp [h]
    simp [hTerm,Finset.sum_ite_eq']
  · intro i v
    unfold rankLoad
    rw [Finset.sum_filter]
    trans (∑ a : E × (I → V), if a.2 i=v then w a else 0)
    · exact hFull (fun a => a.2 i=v)
    rw [Fintype.sum_prod_type]
    exact Finset.sum_congr rfl (fun e _ => hMarg e i v)

#print axioms sparse_positive_copy_marginals
end
end MatroidBounds
