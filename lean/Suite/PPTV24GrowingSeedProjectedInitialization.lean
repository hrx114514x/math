import Suite.PPTV24GrowingSeedActualInitialization
import Suite.PPTV24GrowingSeedLineProjector
namespace LeanSuite.PPTSlot
open Set
open scoped Matrix BigOperators ComplexOrder
open LeanSuite.GlueV10 (marginalL form)
noncomputable section
set_option maxHeartbeats 1500000

def seedProjectedInitialTestData (B : Type) [Fintype B] [LinearOrder B] (q : ℕ) (d : B→ℝ) : Prop :=
    let T := Fin 3↪Sym2 B
    let x := seedCanonicalAnchor
    ∃ s : B→ℝ,∃ h : ℝ,0<h ∧
      let R := (Fintype.card B:ℂ)⁻¹ • growingSeedGram d (growingSeedQ d s h) h s
      R.PosSemidef ∧ ptWord R=R ∧ ptLabel R=R ∧ form (marginalL R) x x=1 ∧
      ∃ u : T→Fin 3→Fin 3→ℂ, ∃ Proj : T→Fin 3→Matrix B B ℂ,
        QuantitativeMultiplicity q 3 Proj ∧
        (∀ T j,(Proj T j).IsHermitian ∧ Proj T j*Proj T j=Proj T j ∧
          ∀ r c,star (Proj T j r c)=Proj T j r c) ∧
        ∀ T, (∀ j,star (u T j)=u T j) ∧ (∑ j,u T j)=x ∧
          ∀ j v, R*ᵥprodVec (u T j) (Proj T j*ᵥv)=0

theorem seed_projected_initial_from_actual_test_data
    (B : Type) [Fintype B] [LinearOrder B] (q : ℕ) (d : B→ℝ) (init : seedInitialTestData B q d) :
    seedProjectedInitialTestData B q d := by
  unfold seedProjectedInitialTestData
  dsimp only
  obtain ⟨s,h,hp,ps,pl,pw,ax,b,u,br,uk,mu⟩ := init
  refine ⟨s,h,hp,ps,pw,pl,ax,u,(fun q j=>seedBobLineProjector (b (q j))),?_,?_,?_⟩
  · intro Z _ Zc y yn
    obtain ⟨T,hT⟩ := mu Z Zc y yn
    exact ⟨T,fun z j=>seed_bob_projector_active (b (T j)) (y z) (br (T j)).2 (hT j z)⟩
  · intro T j
    exact ⟨seed_bob_projector_hermitian _,seed_bob_projector_idempotent _ (br (T j)).2,
      seed_bob_projector_real _ (br (T j)).1⟩
  · intro T
    obtain ⟨ur,us,uz⟩ := uk T
    refine ⟨ur,us,?_⟩
    intro j v
    rw [seed_bob_projector_action]
    exact uz j _

theorem seed_source_projected_initial_test_data (q : ℕ) :
    seedProjectedInitialTestData (Fin (2*q+3)) q (fun j=>2^j.val) :=
  seed_projected_initial_from_actual_test_data _ q _ (seed_source_redundant_initial_test_data q)

#print axioms seed_projected_initial_from_actual_test_data
#print axioms seed_source_projected_initial_test_data
end
end LeanSuite.PPTSlot

