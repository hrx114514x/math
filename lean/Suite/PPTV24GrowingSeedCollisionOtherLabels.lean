import Suite.PPTV24GrowingSeedHzeroSimplicity
namespace LeanSuite.PPTSlot
noncomputable section
variable {B : Type} [DecidableEq B]
def seedCollisionRealRates (d : B→ℝ) (i j : B) : B→ℂ :=
  Function.update (fun k=>(d k:ℂ)) i (-((d i:ℂ)+d j))

theorem seed_collision_other_singletons (d : B→ℝ) (dp : ∀ k,0<d k)
    (hd : Function.Injective d) (i j k l : B) (kl : k≠l)
    (notpair : ¬(k=i ∧ l=j)) :
    seedCollisionRealRates d i j k≠-((d k:ℂ)+d l) := by
  unfold seedCollisionRealRates
  intro e
  by_cases ki : k=i
  · subst k
    simp at e
    have L : d l=d j := by exact_mod_cast e.symm
    exact notpair ⟨rfl,hd L⟩
  · rw [Function.update_of_ne ki] at e
    have rr : d k=-(d k+d l) := by exact_mod_cast e
    linarith [dp k,dp l]

theorem seed_collision_other_pairs (d : B→ℝ) (dp : ∀ k,0<d k)
    (hd : Function.Injective d) (i j k l : B) (kl : k≠l)
    (notpair : ¬((k=i ∧ l=j)∨(k=j ∧ l=i))) :
    -((d k:ℂ)+d l)≠seedCollisionRealRates d i j k ∧
    -((d k:ℂ)+d l)≠seedCollisionRealRates d i j l := by
  constructor
  · exact Ne.symm (seed_collision_other_singletons d dp hd i j k l kl (fun h=>notpair (Or.inl h)))
  · rw [add_comm]
    exact Ne.symm (seed_collision_other_singletons d dp hd i j l k (Ne.symm kl)
      (fun h=>notpair (Or.inr ⟨h.2,h.1⟩)))

#print axioms seed_collision_other_singletons
#print axioms seed_collision_other_pairs
end
end LeanSuite.PPTSlot
