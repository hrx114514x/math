import Suite.FranklHeldOrientationSourceTensor

namespace FranklHeldOrientationFunctionWords
open scoped BigOperators
open FranklHeldOrientationFinite FranklHeldOrientationSourceTensor
open FranklV22YZExteriorHistoricalSeed (heldOrientationExponent)
noncomputable section

universe u
def wordEquiv (S : Type u) : (n : ℕ) → Word S n ≃ (Fin n→S)
  | 0 =>
    { toFun := fun _ i => Fin.elim0 i
      invFun := fun _=>PUnit.unit
      left_inv := fun w=>by cases w; rfl
      right_inv := fun f=>by funext i; exact Fin.elim0 i }
  | n+1 =>
    (Equiv.prodCongr (Equiv.refl S) (wordEquiv S n)).trans (Fin.consEquiv fun _=>S)

@[simp] theorem wordEquiv_succ_apply {S : Type*} (n : ℕ) (w : Word S (n+1)) :
    wordEquiv S (n+1) w = Fin.cons w.1 (wordEquiv S n w.2) := rfl

theorem word_map_commutes {S T : Type*} [Fintype S] [Fintype T]
    (f : S→T) (n : ℕ) (w : Word S n) :
    wordEquiv T n (mapWord f n w) = fun i=>f (wordEquiv S n w i) := by
  induction n with
  | zero => funext i; exact Fin.elim0 i
  | succ n ih =>
    funext i
    refine Fin.cases ?_ (fun j=> ?_) i
    · simp [mapWord]
    · simpa [mapWord] using congrFun (ih w.2) j

theorem word_product_eq_literal {S : Type*} [Fintype S] (p : Law S) (n : ℕ) (w : Word S n) :
    (productWord p n).p w=∏ i, p.p (wordEquiv S n w i) := by
  induction n with
  | zero => simp [productWord]
  | succ n ih =>
    rw [Fin.prod_univ_succ,wordEquiv_succ_apply]
    simp only [Fin.cons_zero,Fin.cons_succ]
    change p.p w.1 * (productWord p n).p w.2 = _
    rw [ih]

variable {A B C D : Type*} [Fintype A] [Fintype B] [Fintype C] [Fintype D]

def pullLaw (e : A≃B) (Q : Law B) : Law A :=
  ⟨fun a=>Q.p (e a),fun a=>Q.nonneg (e a), (Equiv.sum_comp e Q.p).trans Q.total⟩

theorem KL_equiv (e : A≃B) (p q : B→ℝ) :
    KL (fun a=>p (e a)) (fun a=>q (e a))=KL p q := by
  exact Equiv.sum_comp e (fun b=>FranklV22ThreeCopyKLGroup.term (p b) (q b))

theorem push_commutes (e : A≃B) (k : C≃D) (f : A→C) (g : B→D)
    (h : ∀ a,k (f a)=g (e a)) (p : B→ℝ) (x : C) :
    push f (fun a=>p (e a)) x=push g p (k x) := by
  classical
  simp only [push,Finset.sum_filter]
  apply Fintype.sum_equiv e
  intro a
  rw [←h a,k.apply_eq_iff_eq]

/-- A literal function-space reference constructed from the coordinate product,
with normalization proved by reindexing the normalized recursive product. -/
def functionProductFin {S : Type*} [Fintype S] (u : Law S) (n : ℕ) :
    Law (Fin n→S) where
  p w := ∏ i,u.p (w i)
  nonneg w := Finset.prod_nonneg (fun i _=>u.nonneg (w i))
  total := by
    rw [←Equiv.sum_comp (wordEquiv S n)]
    simpa only [←word_product_eq_literal] using (productWord u n).total

def pointwiseMask {I S T : Type*} (f : S→T) (w : I→S) : I→T := fun i=>f (w i)

def functionReindex {I J S : Type*} (e : I≃J) : (J→S)≃(I→S) where
  toFun f := f ∘ e
  invFun f := f ∘ e.symm
  left_inv f := by funext j; simp
  right_inv f := by funext i; simp

def indexedEquiv (I S : Type*) [Fintype I] :
    Word S (Fintype.card I) ≃ (I→S) :=
  (wordEquiv S (Fintype.card I)).trans (functionReindex (Fintype.equivFin I))

@[simp] theorem indexedEquiv_apply {I S : Type*} [Fintype I]
    (w : Word S (Fintype.card I)) (i : I) :
    indexedEquiv I S w i=wordEquiv S (Fintype.card I) w (Fintype.equivFin I i) := rfl

theorem indexed_map_commutes {I S T : Type*} [Fintype I] [Fintype S] [Fintype T]
    (f : S→T) (w : Word S (Fintype.card I)) :
    indexedEquiv I T (mapWord f (Fintype.card I) w) =
      pointwiseMask f (indexedEquiv I S w) := by
  funext i
  simp only [indexedEquiv_apply,pointwiseMask,word_map_commutes]

theorem indexed_product_eq_literal {I S : Type*} [Fintype I] [Fintype S]
    (u : Law S) (w : Word S (Fintype.card I)) :
    (productWord u (Fintype.card I)).p w=∏ i,u.p (indexedEquiv I S w i) := by
  rw [word_product_eq_literal]
  simp only [indexedEquiv_apply]
  exact (Equiv.prod_comp (Fintype.equivFin I) (fun h=>u.p (wordEquiv S _ w h))).symm

local instance allDecidableEq (I : Type*) : DecidableEq I := Classical.decEq I

def functionProduct {I S : Type*} [Fintype I] [Fintype S] (u : Law S) : Law (I→S) where
  p w := ∏ i,u.p (w i)
  nonneg w := Finset.prod_nonneg (fun i _=>u.nonneg (w i))
  total := by
    rw [←Equiv.sum_comp (indexedEquiv I S)]
    simpa only [←indexed_product_eq_literal] using (productWord u (Fintype.card I)).total

theorem actual_held_orientation_functions {I : Type*} [Fintype I]
    {k : ℕ} (K : k=4∨k=8) (P : Law (I→Fin k)) :
    (∑ j : Fin k,KL (push (pointwiseMask (omission j)) P.p) (functionProduct (sourceBern K)).p)≤
      heldOrientationExponent k * KL P.p (functionProduct (sourceUniform K)).p := by
  let e := indexedEquiv I (Fin k)
  let b := indexedEquiv I Bool
  let Q := pullLaw e P
  have X : KL Q.p (productWord (sourceUniform K) (Fintype.card I)).p =
      KL P.p (functionProduct (sourceUniform K)).p := by
    have E : (productWord (sourceUniform K) (Fintype.card I)).p =
        fun w=>(functionProduct (sourceUniform K)).p (e w) := by
      funext w
      exact indexed_product_eq_literal (sourceUniform K) w
    rw [E]
    exact KL_equiv e _ _
  have Y (j : Fin k) :
      KL (push (mapWord (omission j) (Fintype.card I)) Q.p)
        (productWord (sourceBern K) (Fintype.card I)).p =
      KL (push (pointwiseMask (omission j)) P.p) (functionProduct (sourceBern K)).p := by
    have E : (productWord (sourceBern K) (Fintype.card I)).p =
        fun w=>(functionProduct (sourceBern K)).p (b w) := by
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
#print axioms FranklHeldOrientationFunctionWords.word_product_eq_literal
#print axioms FranklHeldOrientationFunctionWords.indexed_product_eq_literal
#print axioms FranklHeldOrientationFunctionWords.actual_held_orientation_functions
