import Suite.FranklV22YZExteriorActualPhysicalMarkedReceipt

namespace FranklV22YZExteriorActualPrefixCountRedundancy
open Finset FranklV22YZLateS30LiteralPrefix FranklV22YZExteriorActualPhysicalMarkedReceipt
open scoped BigOperators
open Classical
variable {S I J A P : Type*} [Fintype S] [Fintype A]

theorem commonJoint_injective_obs (p : S→ℝ) (obs : S→I) (g : I→J) (G : Function.Injective g)
    (x : I) (a : S) :
    commonJoint p (g ∘ obs) (g x) a=commonJoint p obs x a := by
  classical
  unfold commonJoint
  by_cases H : obs a=x
  · simp [H]
  · have N : g (obs a)≠g x := fun J=>H (G J)
    simp [H,N]

theorem commonMass_injective_obs (p : S→ℝ) (obs : S→I) (g : I→J) (G : Function.Injective g)
    (x : I) :
    commonMass p (g ∘ obs) (g x)=commonMass p obs x := by
  unfold commonMass
  simp_rw [commonJoint_injective_obs p obs g G]

theorem commonLaw_injective_obs (p : S→ℝ) (obs : S→I) (g : I→J) (G : Function.Injective g)
    (d : S) (x : I) :
    commonLaw p (g ∘ obs) d (g x)=commonLaw p obs d x := by
  classical
  funext a
  unfold commonLaw
  rw [commonMass_injective_obs p obs g G,commonJoint_injective_obs p obs g G]

def witnessedCount {M : ℕ} (ih : P→Fin M→Bool) (z : P×P) :
    (Fin M→Fin 3) × (P×P) :=
  (countPrefix (ih z.1) (ih z.2),z)

theorem witnessedCount_injective {M : ℕ} (ih : P→Fin M→Bool) :
    Function.Injective (witnessedCount ih) := by
  intro x y h
  exact congrArg Prod.snd h

/-- The exact S10/S5 history C_i^b includes high multiplicity K. When the
own predecessor prefix already contains all high sites, K is a deterministic
function of the pair of prefixes. This is equality of literal observations
and posteriors, not a weakening that forgets any information. -/
theorem literal_own_prefix_count_redundant {M N : ℕ}
    (H : A→Fin M→Bool) (X : A→Fin N→Bool) (pre : A→P)
    (ih : P→Fin M→Bool) (enc : ∀ a,ih (pre a)=H a) (w : A×A→ℝ)
    (d : A×A) (h : P×P) :
    let obs := fun z : A×A=>(pre z.1,pre z.2)
    let obsK := fun z : A×A=>((finiteReceipt H X z).1,pre z.1,pre z.2)
    commonMass w obsK (witnessedCount ih h)=commonMass w obs h ∧
      commonLaw w obsK d (witnessedCount ih h)=commonLaw w obs d h := by
  dsimp only
  have E : (fun z : A×A=>((finiteReceipt H X z).1,pre z.1,pre z.2)) =
      witnessedCount ih ∘ (fun z : A×A=>(pre z.1,pre z.2)) := by
    funext z
    dsimp [finiteReceipt,witnessedCount]
    rw [enc z.1,enc z.2]
  rw [E]
  exact ⟨commonMass_injective_obs _ _ _ (witnessedCount_injective ih) _,
          commonLaw_injective_obs _ _ _ (witnessedCount_injective ih) _ _⟩

end FranklV22YZExteriorActualPrefixCountRedundancy
#print axioms FranklV22YZExteriorActualPrefixCountRedundancy.literal_own_prefix_count_redundant
