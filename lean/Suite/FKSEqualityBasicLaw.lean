import Suite.FKSEqualityOptimalFace
import Suite.FKSEqualityBoundaryLaw

namespace FKS
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 650000
set_option linter.unusedSectionVars false
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]

theorem matching_map_subtype {P : E → Prop} (ed : E → Finset V) (s : Finset {e // P e})
    (hs : Matching (fun e => ed e.val) s) :
    Matching ed (s.map ⟨Subtype.val,Subtype.val_injective⟩) := by
  intro e he f hf h
  obtain ⟨e',he',rfl⟩ := Finset.mem_map.mp he
  obtain ⟨f',hf',rfl⟩ := Finset.mem_map.mp hf
  exact hs e' he' f' hf' (fun r => h (congrArg Subtype.val r))

theorem score_map_subtype {P : E → Prop} (w : E → ℝ) (s : Finset {e // P e}) :
    matchingScore w (s.map ⟨Subtype.val,Subtype.val_injective⟩) =
      matchingScore (fun e => w e.val) s := by simp [matchingScore]

def restrictedBasicLaw
    (ed : E → Finset V) (w : E → ℝ) (M : ℝ) (z : E → ℝ)
    (hrank : ∀ e, 2 ≤ (ed e).card) (hw : ∀ e, 0 < w e)
    (ht : ∀ m, Matching ed m → matchingScore w m ≤ M)
    (hz : z ∈ (fracSet ed).extremePoints ℝ) (hprice : adjustedPrice ed w z=M) :
    let Z := {e : E // 0 < z e}
    ∃ d : EqualityBoundaryLaw (fun e : Z => ed e.val),
      d.x = (fun e : Z => z e.val) ∧ d.w = (fun e : Z => w e.val) ∧
      ∀ s, 0 < d.law s → matchingScore d.w s=M := by
  classical
  let Z := {e : E // 0 < z e}
  let edges (e : Z) := ed e.val
  let wZ (e : Z) := w e.val
  let zZ (e : Z) := z e.val
  have he (e : Z) : (edges e).Nonempty := Finset.card_pos.mp (by change 0 < (ed e.val).card; have H := hrank e.val; omega)
  obtain ⟨hZ,_⟩ := MatroidBounds.restrict_extreme_to_positive_support ed z hz
  change zZ ∈ (fracSet edges).extremePoints ℝ at hZ
  obtain ⟨p,hp,hy⟩ := general_nonuniform_FKS edges he zZ hZ.1
  have hBound (s : Finset Z) (hs : Matching edges s) : matchingScore wZ s ≤ M := by
    rw [← score_map_subtype w]
    exact ht _ (matching_map_subtype ed s hs)
  have hpriceZ : objective wZ (marginal p)=M := by
    rw [show marginal p=edgeMass edges zZ from funext hy,← adjustedPrice_eval,← hprice]
    rw [adjustedPrice_eval,adjustedPrice_eval]
    unfold objective
    change (∑ e : Z, w e.val * edgeMass ed z e.val)=∑ e : E,w e*edgeMass ed z e
    rw [← Finset.subtype_univ (fun a : E => 0 < z a),Finset.sum_subtype_eq_sum_filter
      (fun a => w a*edgeMass ed z a),Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro e _
    by_cases H : 0 < z e
    · simp only [if_pos H]
    · have h0 := le_antisymm (le_of_not_gt H) (hz.1.1 e)
      simp only [if_neg H,edgeMass,h0,mul_zero,ite_self]
  have hS := law_score_equal_on_support edges wZ M p hp hBound hpriceZ
  have hMax (s : Finset Z) (hs : 0 < p s) : MaximalWeight edges wZ s := by
    refine ⟨hp.2.2 s hs,fun t ht => ?_⟩
    change matchingScore wZ t ≤ matchingScore wZ s
    rw [hS s hs]
    exact hBound t ht
  let d : EqualityBoundaryLaw edges :=
    ⟨zZ,wZ,p,hZ,fun e => e.property,fun e => hw e.val,hp,hy,hMax,fun e => hrank e.val⟩
  exact ⟨d,rfl,rfl,hS⟩

#print axioms matching_map_subtype
#print axioms restrictedBasicLaw
end
end FKS
