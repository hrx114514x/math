import Suite.PPTV24GrowingSeedGlobalExchange
import Suite.PPTV24GrowingSeedPermutationTests
namespace LeanSuite.PPTSlot
open Filter
open scoped Topology
noncomputable section
set_option maxHeartbeats 1600000
variable {B : Type} [Fintype B] [LinearOrder B]
local notation "E" => ℂ × ℂ × ℂ × (B→ℂ)
local notation "P" => (B→ℂ) × ℂ
local notation "F" => (Sym2 B→E)

theorem seed_singleton_embedding : Function.Injective (fun k : B=>Sym2.mk (k,k)) := by
  intro a b e
  have h := congrArg seedSymInf e
  change min a a=min b b at h
  simpa using h

theorem seed_all_full_spark_determinants_nonzero_germs
    (d : B→ℝ) (dp : ∀ k,0<d k) (dh : Function.Injective d)
    (i₀ : B) (K : P→F)
    (KG : seedHFamilyGerm (fun k=>(d k:ℂ)) seedSymInf
      (seedBaseRates d) (fun Q=>seedHzeroLabeledLift d i₀ Q (d i₀:ℂ)) K)
    (a : Fin 3↪B) :
    (∀ q : Fin 3↪Sym2 B, ¬seedFamilyAliceDet q∘K =ᶠ[𝓝 (seedBaseRates d)] 0) ∧
    (∀ q : B↪Sym2 B, ¬seedFamilyBobDet q∘K =ᶠ[𝓝 (seedBaseRates d)] 0) := by
  let si : B↪Sym2 B := ⟨fun k=>Sym2.mk (k,k),seed_singleton_embedding⟩
  let Q₁ (q : Fin 3↪Sym2 B) := ¬seedFamilyAliceDet q∘K =ᶠ[𝓝 (seedBaseRates d)] 0
  let Q₂ (q : B↪Sym2 B) := ¬seedFamilyBobDet q∘K =ᶠ[𝓝 (seedBaseRates d)] 0
  have base₁ : Q₁ (a.trans si) := by
    intro e
    have eq := e.self_of_nhds
    change seedFamilyAliceDet (fun k=>Sym2.mk (a k,a k)) (K (seedBaseRates d))=0 at eq
    rw [KG.2.1] at eq
    exact seed_alice_singleton_triple_det d dh i₀ a eq
  have base₂ : Q₂ si := by
    intro e
    have eq := e.self_of_nhds
    change seedFamilyBobDet (fun k=>Sym2.mk (k,k)) (K (seedBaseRates d))=0 at eq
    rw [KG.2.1,seed_bob_singleton_basis_det] at eq
    exact one_ne_zero eq
  have move₁ (i j : B) (ij : i≠j) (q : Fin 3↪Sym2 B) :
      Q₁ (q.trans (Equiv.swap (Sym2.mk (i,i)) (Sym2.mk (i,j))).toEmbedding)↔Q₁ q := by
    have h := seed_source_base_analytic_transposition d dp dh i j i₀ ij K KG (seedFamilyAliceDet q)
        (fun b=>seed_family_alice_det_analytic q b) (seed_alice_test_gauge_invariant q)
    exact not_congr h.symm
  have move₂ (i j : B) (ij : i≠j) (q : B↪Sym2 B) :
      Q₂ (q.trans (Equiv.swap (Sym2.mk (i,i)) (Sym2.mk (i,j))).toEmbedding)↔Q₂ q := by
    have h := seed_source_base_analytic_transposition d dp dh i j i₀ ij K KG (seedFamilyBobDet q)
        (fun b=>seed_family_bob_det_analytic q b) (seed_bob_test_gauge_invariant q)
    exact not_congr h.symm
  exact ⟨seed_singleton_pair_moves_all_injective_tests Q₁ _ base₁ move₁,
    seed_singleton_pair_moves_all_injective_tests Q₂ _ base₂ move₂⟩

#print axioms seed_all_full_spark_determinants_nonzero_germs
end
end LeanSuite.PPTSlot
