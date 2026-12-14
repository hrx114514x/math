import Suite.PPTActivationForwardMaskTree
import Suite.PPTV15TensorExpect
namespace PPTActivationForward
open LeanSuite.PPTSlot (tensorProductMatrix)
open scoped Matrix BigOperators ComplexOrder Kronecker
noncomputable section
variable {A I : Type} [Fintype A] [DecidableEq A] [Fintype I] [DecidableEq I]
set_option maxHeartbeats 1400000

def wordProjection {n : ℕ} (Q : I→Matrix A A ℂ) (w : Fin n→I) : Matrix (Fin n→A) (Fin n→A) ℂ :=
  tensorProductMatrix (fun i=>Q (w i))

theorem word_projection_cons_entry {n : ℕ} (Q : I→Matrix A A ℂ)
    (i : I) (w : Fin n→I) (a b : Fin (n+1)→A) :
    wordProjection Q (Fin.cons i w) a b=
      Q i (a 0) (b 0)*wordProjection Q w (Fin.tail a) (Fin.tail b) := by
  simp only [wordProjection,tensorProductMatrix,Matrix.of_apply,
    Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ,Fin.tail]

theorem mask_tree_value_exact (Q : I→Matrix A A ℂ)
    {n : ℕ} (t : MaskTree I n) :
    t.render.value Q=∑ w : Fin n→I,(t.probability w:ℂ)•wordProjection Q w := by
  classical
  induction n with
  | zero =>
    letI : Unique (Fin 0→I) := ⟨⟨Fin.elim0⟩,fun w=>funext (fun i=>Fin.elim0 i)⟩
    letI : Unique (Fin 0→A) := ⟨⟨Fin.elim0⟩,fun w=>funext (fun i=>Fin.elim0 i)⟩
    ext a b
    have e : a=b := Subsingleton.elim _ _
    simp [MaskTree.render,PPTActivationAdaptive.Tree.value,MaskTree.probability,wordProjection,
      tensorProductMatrix,Matrix.one_apply,e]
  | succ n ih =>
    let e : I×(Fin n→I) ≃ (Fin (n+1)→I) := Fin.consEquiv (fun _ : Fin (n+1)=>I)
    rw [←Equiv.sum_comp e (fun w=>(t.probability w:ℂ)•wordProjection Q w),Fintype.sum_prod_type]
    ext a b
    have esp (i : I) (w : Fin n→I) : e (i,w)=Fin.cons i w := rfl
    simp only [MaskTree.render,PPTActivationAdaptive.Tree.value,Matrix.submatrix_apply,
      Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,Matrix.kronecker_apply,Matrix.kroneckerMap_apply,
      ih,esp,word_projection_cons_entry]
    change (∑ i,(maskWeight t.1 i:ℂ)*(Q i (a 0) (b 0)*
      ∑ w,((t.2 i).probability w:ℂ)*wordProjection Q w (Fin.tail a) (Fin.tail b)))=
      ∑ i,∑ w,(t.probability (Fin.cons i w):ℂ)*
        (Q i (a 0) (b 0)*wordProjection Q w (Fin.tail a) (Fin.tail b))
    simp only [MaskTree.probability,Fin.cons_zero,Fin.tail_cons,Complex.ofReal_mul,Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _=>Finset.sum_congr rfl (fun w _=>by ring))

theorem mask_tree_projection_admissible
    (Good : Finset I→Prop) (Q : I→Matrix A A ℂ) (c : ℝ)
    (hbase : ∀ S,Good S→((c:ℂ)•(1:Matrix A A ℂ)-∑ i,(maskWeight S i:ℂ)•Q i).PosSemidef)
    {n : ℕ} (t : MaskTree I n) (ht : t.valid Good) : t.render.admissible Q c := by
  induction n with
  | zero=>exact trivial
  | succ n ih=>
    exact ⟨mask_weight_nonneg t.1,hbase t.1 ht.1,fun i=>ih _ (ht.2 i)⟩

theorem mask_tree_mean_psd_dominated
    (Good : Finset I→Prop) (Q : I→Matrix A A ℂ) (c : ℝ) (c0 : 0≤c)
    (hq : ∀ i,PPTActivationEffects.OrthogonalProjection (Q i))
    (hbase : ∀ S,Good S→((c:ℂ)•(1:Matrix A A ℂ)-∑ i,(maskWeight S i:ℂ)•Q i).PosSemidef)
    {n : ℕ} (t : MaskTree I n) (ht : t.valid Good) :
    (((c^n:ℝ):ℂ)•(1:Matrix (Fin n→A) (Fin n→A) ℂ)-
      ∑ w,(t.probability w:ℂ)•wordProjection Q w).PosSemidef := by
  rw [←mask_tree_value_exact]
  exact PPTActivationAdaptive.adaptive_tensor_upper Q c c0 hq _ (mask_tree_projection_admissible Good Q c hbase t ht)

#print axioms mask_tree_value_exact
#print axioms mask_tree_mean_psd_dominated
end
end PPTActivationForward
