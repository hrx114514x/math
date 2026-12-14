import Suite.MatroidV22SparseMixedSource

open scoped BigOperators
namespace MatroidBounds
noncomputable section
attribute [local instance] Classical.propDecidable
variable {E C B V : Type} [Fintype E] [Fintype C] [Fintype B] [Fintype V]
  [DecidableEq E] [DecidableEq C] [DecidableEq B] [DecidableEq V] [Nonempty C] [Nonempty V]

private theorem mixed_eval_objective (f : (E → ℝ) →L[ℝ] ℝ) (y : E → ℝ) :
    f y = Critical.objective (fun e => f (Pi.single e 1)) y := by
  classical
  have e : (∑ e : E, y e • ((Pi.single e 1) : E → ℝ)) = y := by
    funext i
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.single_apply,mul_ite,mul_one,mul_zero]
    simp [Finset.sum_ite_eq,Finset.sum_ite_eq']
  calc
    _ = f (∑ e : E, y e • ((Pi.single e 1) : E → ℝ)) := congrArg f e.symm
    _ = _ := by
      rw [map_sum, Critical.objective]
      apply Finset.sum_congr rfl
      intro i _
      simp [mul_comm]

/-- Full marginal-vector Thm. 6: arbitrary original ranks, with loops and
zero-mass coordinates, either literal exceptional-count condition, and
both the standard and no-plane objective bounds. -/
theorem sparse_mixed_transversal_original_rank_inclusion
    (part : C→E→B) (r : C×B→Finset E→ℕ)
    (hr0 : ∀ i,r i ∅=0) (hrC : ∀ i S,r i S≤S.card)
    (hrM : ∀ i,∀ ⦃S T⦄,S⊆T → r i S≤r i T)
    (hrS : ∀ i S T,r i (S∪T)+r i (S∩T)≤r i S+r i T)
    (exceptional : C→B→Prop) (adj : C→B→E→V→Prop)
    (hMatch : ∀ c b,¬exceptional c b → ∀ S,(∀ e∈S,part c e=b) →
      (r (c,b) S=S.card ↔ ∃ a : E→Option V,Set.InjOn a (↑S : Set E) ∧
        ∀ e∈S,∃ v,a e=some v ∧ adj c b e v))
    (x : E→ℝ) (hx : ∀ e,0≤x e)
    (hFeas : ∀ c A,rankLoad x A≤sparseDirectRank part r c A)
    (d : ℕ) (hd : 10^10≤d+1) (hK : Fintype.card C=d+1)
    (hExc : (∃ A : Finset C,A.card≤Fintype.card C/1000 ∧
      ∀ c,c∉A → ∀ b,¬exceptional c b) ∨
      (∀ e,((Finset.univ : Finset C).filter (fun c => exceptional c (part c e))).card≤
        Fintype.card C/1000-1))
    (improve : Bool) (hNo : improve=true → ¬HasFiniteProjectivePlane d) :
    let β := (d:ℝ)-(if improve then 1/(1000*((d:ℝ)+1)) else 0)
    (fun e => x e/β)∈Critical.LawHull (commonRankIndependent (sparseDirectRank part r)) := by
  classical
  let β := (d:ℝ)-(if improve then 1/(1000*((d:ℝ)+1)) else 0)
  let valid := commonRankIndependent (sparseDirectRank part r)
  let y (e : E) := x e/β
  change y∈Critical.LawHull valid
  have hβ : 0<β := by
    have hd' : (2:ℝ)≤d := by exact_mod_cast (show 2≤d by omega)
    have hpos : 0<1000*((d:ℝ)+1) := by positivity
    have hh : (1:ℝ)/(1000*((d:ℝ)+1))≤1 := (div_le_iff₀ hpos).mpr (by linarith)
    dsimp [β]
    split <;> linarith
  apply Classical.byContradiction
  intro hBad
  obtain ⟨f,t,hf,ht⟩ := geometric_hahn_banach_closed_point
    (Critical.lawHull_convex valid) (Critical.lawHull_compact valid).isClosed hBad
  let q (e : E) := f (Pi.single e 1)
  obtain ⟨S,hS,hBound⟩ := sparse_mixed_transversal_original_weighted part r hr0 hrC hrM hrS
    exceptional adj hMatch x q hx hFeas d hd hK hExc improve hNo
  have hL := hf _ (Critical.real_indicator_mem_hull valid S hS)
  rw [mixed_eval_objective,Critical.objective_indicator] at hL
  rw [mixed_eval_objective] at ht
  change t<Critical.objective q y at ht
  change rankLoad q S<t at hL
  have hObj : Critical.objective q y≤rankLoad q S := by
    unfold Critical.objective
    dsimp only [y]
    simp only [← mul_div_assoc,← Finset.sum_div]
    exact (div_le_iff₀ hβ).mpr (hBound.trans_eq (mul_comm _ _))
  linarith only [hObj,hL,ht]

#print axioms sparse_mixed_transversal_original_rank_inclusion
end
end MatroidBounds
