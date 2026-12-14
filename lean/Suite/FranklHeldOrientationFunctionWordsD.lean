import Suite.FranklHeldOrientationFunctionWords
namespace FranklHeldOrientationFunctionWords
open scoped BigOperators
open FranklHeldOrientationFinite FranklHeldOrientationSourceTensor
open FranklV22YZExteriorHistoricalSeed (heldOrientationExponent)
noncomputable section
def functionProductD {I S : Type*} [Fintype I] [DecidableEq I] [Fintype S] (u : Law S) : Law (I→S) where
  p w := ∏ i,u.p (w i)
  nonneg w := Finset.prod_nonneg (fun i _=>u.nonneg (w i))
  total := by
    rw [←Equiv.sum_comp (indexedEquiv I S)]
    simpa only [←indexed_product_eq_literal] using (productWord u (Fintype.card I)).total

theorem actual_held_orientation_functionsD {I : Type*} [Fintype I] [DecidableEq I]
    {k : ℕ} (K : k=4∨k=8) (P : Law (I→Fin k)) :
    (∑ j : Fin k,KL (push (pointwiseMask (omission j)) P.p) (functionProductD (sourceBern K)).p)≤
      heldOrientationExponent k * KL P.p (functionProductD (sourceUniform K)).p := by
  let e := indexedEquiv I (Fin k)
  let b := indexedEquiv I Bool
  let Q := pullLaw e P
  have X : KL Q.p (productWord (sourceUniform K) (Fintype.card I)).p =
      KL P.p (functionProductD (sourceUniform K)).p := by
    have E : (productWord (sourceUniform K) (Fintype.card I)).p =
        fun w=>(functionProductD (sourceUniform K)).p (e w) := by
      funext w
      exact indexed_product_eq_literal (sourceUniform K) w
    rw [E]
    exact KL_equiv e _ _
  have Y (j : Fin k) :
      KL (push (mapWord (omission j) (Fintype.card I)) Q.p)
        (productWord (sourceBern K) (Fintype.card I)).p =
      KL (push (pointwiseMask (omission j)) P.p) (functionProductD (sourceBern K)).p := by
    have E : (productWord (sourceBern K) (Fintype.card I)).p =
        fun w=>(functionProductD (sourceBern K)).p (b w) := by
      funext w
      exact indexed_product_eq_literal (sourceBern K) w
    have H : push (mapWord (omission j) (Fintype.card I)) Q.p =
        fun w=>push (pointwiseMask (omission j)) P.p (b w) := by
      funext w
      exact push_commutes e b _ _ (indexed_map_commutes (omission j)) P.p w
    rw [E,H]
    exact KL_equiv b _ _
  have V := actual_held_orientation_tensor_4_or_8 K (Fintype.card I) Q
  simp_rw [X,Y] at V
  exact V

end
end FranklHeldOrientationFunctionWords
#print axioms FranklHeldOrientationFunctionWords.actual_held_orientation_functionsD
