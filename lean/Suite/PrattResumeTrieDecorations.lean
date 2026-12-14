import Suite.PrattResumeCanonicalTrie
import Suite.PrattResumeActualPlaneWeights

namespace Pratt
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 1800000
variable {α : Type*} [DecidableEq α]

def prattForestWeight (w : ℕ→ℝ) : PrattLabelledForest→ℝ
  | .empty => 1
  | .branch m a b => (w m*prattForestWeight w a)*prattForestWeight w b

def prattDecoratedShape (M : Finset ℕ) (G : α→Prop) [DecidablePred G]
    (next : ℕ→α→α) : PlaneForest→α→Finset PrattLabelledForest
  | .empty,_ => {.empty}
  | .branch a b,q =>
    (M.filter (fun m=>G (next m q))).biUnion (fun m =>
      ((prattDecoratedShape M G next a (next m q)).product (prattDecoratedShape M G next b q)).image
        (fun p=>.branch m p.1 p.2))

/-- Sum of all individual decorations with genuine multiplier weights,
    not just an upper bound over endpoint states. -/
theorem pratt_decorated_shape_exact (M : Finset ℕ) (G : α→Prop) [DecidablePred G]
    (next : ℕ→α→α) (S : Finset α) (hS : ∀ q m,m∈M→G (next m q)→next m q∈S)
    (w : ℕ→ℝ) (f : PlaneForest) (q : α) :
    ∑ d∈prattDecoratedShape M G next f q,prattForestWeight w d =
      prattUncompressedMass S (prattTransitionKernel M G next w) f q := by
  classical
  induction f generalizing q with
  | empty => simp [prattDecoratedShape,prattForestWeight,prattUncompressedMass]
  | branch a b ha hb =>
    rw [prattDecoratedShape,Finset.sum_biUnion,prattUncompressedMass,pratt_transition_sum S M G next w hS]
    · rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro m hm
      rw [Finset.sum_image (fun x _ y _ h=>Prod.ext (PrattLabelledForest.branch.inj h).2.1
        (PrattLabelledForest.branch.inj h).2.2)]
      change (∑ x ∈ prattDecoratedShape M G next a (next m q) ×ˢ prattDecoratedShape M G next b q,
        prattForestWeight w (PrattLabelledForest.branch m x.1 x.2)) = _
      rw [Finset.sum_product]
      simp only [prattForestWeight]
      rw [← ha,← hb]
      let A₀ := prattDecoratedShape M G next a (next m q)
      let B₀ := prattDecoratedShape M G next b q
      change (∑ d∈A₀,∑ e∈B₀,w m*prattForestWeight w d*prattForestWeight w e)=_
      calc
        _ = ∑ d∈A₀,(w m*prattForestWeight w d)*(∑ e∈B₀,prattForestWeight w e) :=
          Finset.sum_congr rfl (fun _ _=>(Finset.mul_sum _ _ _).symm)
        _ = (∑ d∈A₀,w m*prattForestWeight w d)*(∑ e∈B₀,prattForestWeight w e) :=
          (Finset.sum_mul _ _ _).symm
        _ = _ := by rw [←Finset.mul_sum]
    · intro m hm n hn hmn
      apply Finset.disjoint_left.mpr
      intro d h₁ h₂
      obtain ⟨u,hu,rfl⟩:=Finset.mem_image.mp h₁
      obtain ⟨v,hv,H⟩:=Finset.mem_image.mp h₂
      exact hmn ((PrattLabelledForest.branch.inj H).1.symm)

theorem pratt_actual_decorated_shape_weights (Y : ℕ) (F τ : ℝ)
    (hF : 1≤F) (hτ : 0≤τ) (hτ₂ : τ≤2)
    (hY : 3904*Real.log 2≤Real.log (Y:ℝ)) (hYp : 0<Y)
    (I : Finset ℕ) (N : ℕ) (hI : ∀ i∈I,i ≤ N)
    (f : PlaneForest) (q : ℕ) (hq : q.Coprime (prattCutoffModulus Y)) :
    let P := prattCutoffModulus Y
    let B (i : ℕ) := if prattScale i≤F*Real.log (Y:ℝ) then prattMultiplierIndex i else ∅
    ∑ d∈prattDecoratedShape (I.biUnion B) (fun p=>p.Coprime P) (fun m a=>(m*a+1)%P) f (q%P),
      prattForestWeight (fun m=>τ/(m:ℝ)) d ≤
      (prattTVConstant F)^f.nodes*((prattScale N/prattScale 0)^(1/4:ℝ))^(2*f.leaves) := by
  classical
  let P := prattCutoffModulus Y
  let B (i : ℕ) := if prattScale i≤F*Real.log (Y:ℝ) then prattMultiplierIndex i else ∅
  have hp : 0<P := by
    unfold P prattCutoffModulus
    exact Finset.prod_pos (fun m hm=>(Finset.mem_filter.mp hm).2.pos)
  have HS (q m : ℕ) (_hm : m∈I.biUnion B) (HG : ((m*q+1)%P).Coprime P) :
      (m*q+1)%P∈prattGoodResidues P :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ hp),HG⟩
  dsimp only
  rw [pratt_decorated_shape_exact (I.biUnion B) _ _ (prattGoodResidues P) HS]
  exact pratt_actual_local_plane_weights Y F τ hF hτ hτ₂ hY hYp I N hI f q hq

#print axioms pratt_decorated_shape_exact
#print axioms pratt_actual_decorated_shape_weights
end
end Pratt
