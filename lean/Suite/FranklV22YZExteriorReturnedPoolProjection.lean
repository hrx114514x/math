import Suite.FranklV22YZExteriorOwnReference

namespace FranklV22YZExteriorActualCross
open Finset FranklV10MaskedCoarsen
open scoped BigOperators

abbrev ReturnedHistories (k m n : ℕ) := Fin k → Fin 2 → Prefix (Fin m→Bool) n

noncomputable def returnPooledBit {k : ℕ} (v : Fin k→Bool) : Bool :=
  decide (∃ j,v j=true)

noncomputable def actualReturnedPoolHigh {Ω : Type*} {k m : ℕ}
    (H : Ω→Fin k→Fin 2→Fin m→Bool) (o : Ω) (b : Fin m) : Bool :=
  returnPooledBit (fun j=>H o j 0 b)

noncomputable def actualReturnedPoolExterior {Ω : Type*} {k n : ℕ}
    (X : Ω→Fin k→Fin 2→Fin n→Bool) (o : Ω) (b : Fin n) : Bool :=
  returnPooledBit (fun j=>X o j 0 b)

def actualAllReturnedHistories {Ω : Type*} {k m n : ℕ}
    (H : Ω→Fin k→Fin 2→Fin m→Bool) (X : Ω→Fin k→Fin 2→Fin n→Bool)
    (i : Fin n) (o : Ω) : ReturnedHistories k m n :=
  fun j a=>readPrefix (fun o=>H o j a) (fun o=>X o j a) i.val o

noncomputable def actualProjectReturnedPool {k m n : ℕ} (i : Fin n)
    (P : ReturnedHistories k m n) : Prefix (Fin m→Bool) n :=
  (fun b=>returnPooledBit (fun j=>(P j 0).1 b),
   fun b=>if b.val < i.val then some (returnPooledBit (fun j=>((P j 0).2 b).getD false)) else none)

theorem actual_returned_pool_prefix_projection {Ω : Type*} {k m n : ℕ}
    (H : Ω→Fin k→Fin 2→Fin m→Bool) (X : Ω→Fin k→Fin 2→Fin n→Bool)
    (i : Fin n) (o : Ω) :
    actualProjectReturnedPool i (actualAllReturnedHistories H X i o) =
      readPrefix (actualReturnedPoolHigh H) (actualReturnedPoolExterior X) i.val o := by
  apply Prod.ext
  · rfl
  · funext b
    by_cases B : b < i <;>
      simp [actualProjectReturnedPool,actualAllReturnedHistories,readPrefix,
        actualReturnedPoolExterior,B]

theorem actual_returned_pool_exterior_entropy {Ω : Type*} [Fintype Ω] {k m n : ℕ}
    (p : Ω→ℝ) (hp : ∀ o,0≤p o)
    (H : Ω→Fin k→Fin 2→Fin m→Bool) (X : Ω→Fin k→Fin 2→Fin n→Bool) :
    (∑ i : Fin n,conditionalEntropy univ p (fun o=>actualReturnedPoolExterior X o i)
      (actualAllReturnedHistories H X i)) ≤ FranklV22YZReceiptFuture.cond p (actualReturnedPoolExterior X) (actualReturnedPoolHigh H) :=
  actual_own_reference_exterior_receiver p hp _ _ _ actualProjectReturnedPool
    (actual_returned_pool_prefix_projection H X)

end FranklV22YZExteriorActualCross
#print axioms FranklV22YZExteriorActualCross.actual_returned_pool_prefix_projection
#print axioms FranklV22YZExteriorActualCross.actual_returned_pool_exterior_entropy
