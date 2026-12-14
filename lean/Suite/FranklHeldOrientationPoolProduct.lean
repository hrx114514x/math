import Suite.FranklHeldOrientationPhysicalPoolReference

namespace FranklHeldOrientationPoolProduct
open scoped BigOperators
open Finset FranklHeldOrientationFinite FranklHeldOrientationSourceTensor
open FranklHeldOrientationFixedCells FranklHeldOrientationPhysicalPoolReference
open FranklHeldOrientationFunctionWords (functionProductD)
open FranklV22YZExteriorHeldReference FranklV22YZExteriorHistoricalSeed
noncomputable section

def poolSiteRef (j : ℕ) (c : Fin 3) (b : Bool) : ℝ :=
  if b then sourceSeedPresence j c else 1-sourceSeedPresence j c

theorem poolSite_pinned (j : ℕ) {c : Fin 3} (h : c≠1) (b : Bool) :
    poolSiteRef j c b=if b=decide (c=2) then 1 else 0 := by
  have T : c=0∨c=1∨c=2 := by fin_cases c <;> decide
  rcases T with (rfl|rfl|rfl)
  · have E : (0:Fin 3)≠2 := by decide
    have F : (0:Fin 3)≠1 := by decide
    cases b <;> simp [poolSiteRef,sourceSeedPresence,E,F]
  · exact (h rfl).elim
  · have E : (2:Fin 3)≠0 := by decide
    have F : (2:Fin 3)≠1 := by decide
    cases b <;> simp [poolSiteRef,sourceSeedPresence,E,F]

theorem poolSite_free (j : ℕ) (J : 2^j=4∨2^j=8) (b : Bool) :
    poolSiteRef j 1 (!b)=(sourceBern J).p b := by
  cases b <;> simp [poolSiteRef,sourceSeedPresence,sourceBern,ber,div_pow]

theorem filled_product_ref {M j : ℕ} (J : 2^j=4∨2^j=8)
    (v : Fin M→Fin 3) (b : Fin M→Bool) :
    push (fillPool v) (functionProductD (sourceBern J)).p b = ∏ i,poolSiteRef j (v i) (b i) := by
  classical
  by_cases R : b∈Set.range (fillPool v)
  · obtain ⟨w,rfl⟩ := R
    rw [source_pool_reference_eval]
    let F (i : Fin M) := poolSiteRef j (v i) (fillPool v w i)
    change (∏ i,(sourceBern J).p (w i))=∏ i,F i
    rw [←Fintype.prod_subtype_mul_prod_subtype (fun i=>v i=1) F]
    have L : (∏ i : FreeSite v,F i.val)=∏ i,(sourceBern J).p (w i) := by
      apply prod_congr rfl
      intro i _
      unfold F
      rw [show fillPool v w i.val= !(w i) by simp [fillPool,i.property],i.property]
      exact poolSite_free j J (w i)
    have H : (∏ i : {a : Fin M // ¬v a=1},F i.val)=1 := by
      apply prod_eq_one
      intro i _
      unfold F
      rw [poolSite_pinned j i.property]
      simp [fillPool,i.property]
    rw [L,H,mul_one]
  · rw [source_pool_reference_outside J v b R]
    have E : ∃ i : Fin M,v i≠1 ∧ b i≠decide (v i=2) := by
      by_contra! C
      apply R
      refine ⟨fun i=> !(b i.val),?_⟩
      funext i
      by_cases L : v i=1
      · simp [fillPool,L]
      · simpa [fillPool,L] using (C i L).symm
    obtain ⟨i,Hi,B⟩ := E
    symm
    apply Finset.prod_eq_zero (mem_univ i)
    simp [poolSite_pinned j Hi,B]

end
end FranklHeldOrientationPoolProduct
#print axioms FranklHeldOrientationPoolProduct.filled_product_ref

