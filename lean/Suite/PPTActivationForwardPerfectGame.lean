import Suite.PPTActivationForwardFirstStage
import Suite.PPTActivationForwardActualMoment
import Suite.PPTActivationForwardFlatten
import Suite.PPTActivationActualUniformProductGap
import Suite.PPTActivationBorn
namespace PPTActivationForward
open LeanSuite.PPTSlot (partyTensorPower partyTensorPower_pos partyTensorPower_trace tensorProductMatrix)
open PPTActivationFiniteGame PPTActivationSteering PPTActivationEffects PPTActivationGame
open scoped Matrix Matrix.L2OpNorm ComplexOrder BigOperators
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 4200
variable {A B I : Type} [Fintype A] [DecidableEq A] [Nonempty A] [Fintype B] [DecidableEq B] [Nonempty B]
  [Fintype I] [DecidableEq I]

structure ActualPerfectTensorGame (R : Matrix (A×B) (A×B) ℂ) where
  copies : ℕ
  copies_pos : 0<copies
  QA : Type
  QB : Type
  AA : Type
  AB : Type
  [fQA : Fintype QA]
  [fQB : Fintype QB]
  [fAA : Fintype AA]
  [fAB : Fintype AB]
  [nQA : Nonempty QA]
  [nQB : Nonempty QB]
  [nAA : Nonempty AA]
  [nAB : Nonempty AB]
  U : QA→AA→Matrix (Fin copies→A) (Fin copies→A) ℂ
  V : QB→AB→Matrix (Fin copies→B) (Fin copies→B) ℂ
  povmA : ∀ x,POVM (U x)
  povmB : ∀ y,POVM (V y)
  losing : QA→QB→AA→AB→Prop
  born_nonnegative : ∀ x y a b, 0≤weight (partyTensorPower (fun _ : Fin copies=>R)) (U x a) (V y b)
  born_normalized : ∀ x y, (∑ a,∑ b,weight (partyTensorPower (fun _ : Fin copies=>R)) (U x a) (V y b))=1
  perfect : ∀ x y a b, losing x y a b→weight (partyTensorPower (fun _ : Fin copies=>R)) (U x a) (V y b)=0
  classical_fails : ∀ f : QA→AA,∀ g : QB→AB,∃ x y,losing x y (f x) (g y)

attribute [instance] ActualPerfectTensorGame.fQA ActualPerfectTensorGame.fQB
  ActualPerfectTensorGame.fAA ActualPerfectTensorGame.fAB ActualPerfectTensorGame.nQA
  ActualPerfectTensorGame.nQB ActualPerfectTensorGame.nAA ActualPerfectTensorGame.nAB

theorem actual_finite_tensor_steering_gives_perfect_game [Nonempty I]
    (R : Matrix (A×B) (A×B) ℂ) (rp : R.PosSemidef) (rt : R.trace=1)
    (S : FiniteTensorSteering I R) : Nonempty (ActualPerfectTensorGame R) := by
  classical
  let n := S.copies
  let X := S.X
  let O := Fin n→I
  let T := partyTensorPower (fun _ : Fin n=>R)
  let B₀ := Fin n→B
  have pT : T.PosSemidef := partyTensorPower_pos _ (fun _=>rp)
  have trT : T.trace=1 := by
    change (partyTensorPower (fun _ : Fin n=>R)).trace=1
    rw [partyTensorPower_trace]
    simp only [rt,Finset.prod_const_one]
  have spectra (x : X) (o : O) := exists_actual_supportProjection (conditional T (S.U x o))
    (conditional_hermitian T (S.U x o) pT.1 ((S.povm x).1 o).1)
  choose P Pdata using spectra
  have point (x : X) (o : O) := (Pdata x o).1
  have steered (f : X→O) (v : B₀→ℂ) (h : ∀ x,P x (f x)*ᵥv=v) : v=0 :=
    S.disjoint_support f v (fun x=>((Pdata x (f x)).2.2 v).1 (h x))
  obtain ⟨r,target,_,γ,_,γ1,tight⟩ := actual_surjective_power_two_uniform_projection_gap P point steered
  obtain ⟨k,kpos,small⟩:=actual_arbitrary_tables_amplify P point r target γ γ1 tight
  let XX := Fin k→X
  let OO := Fin k→O
  let UU (q : XX) (a : OO) := tensorProductMatrix (fun j=>S.U (q j) (a j))
  let PP (q : XX) (a : OO) := tensorProductMatrix (fun j=>P (q j) (a j))
  let TT := partyTensorPower (fun _ : Fin k=>T)
  let p : (XX→OO)→XX→ℝ := fun _ _=>((Fintype.card X:ℝ)^k)⁻¹
  have rr : TT.PosSemidef := partyTensorPower_pos _ (fun _=>pT)
  have tt : TT.trace=1 := by
    change (partyTensorPower (fun _ : Fin k=>T)).trace=1
    rw [partyTensorPower_trace]
    simp only [trT,Finset.prod_const_one]
  have hU (q : XX) : POVM (UU q) := tensor_povm _ (fun j=>S.povm (q j))
  have hP (q : XX) (o : OO) : OrthogonalProjection (PP q o) := tensor_projection _ (fun _=>point _ _)
  have hSupport (q : XX) (o : OO) : PP q o*conditional TT (UU q o)=conditional TT (UU q o) :=
    tensor_conditional_support _ _ _ (fun j=>(Pdata (q j) (o j)).2.1)
  have p0 : ∀ f q,0≤p f q := fun _ _=>inv_nonneg.mpr (pow_nonneg (by positivity) _)
  have pp : ∀ f,∑ q,p f q=1 := fun _=>actual_uniform_product_question_weight (X:=X) k
  obtain ⟨V,pV,perfect,classical⟩ := second_stage_perfect_game TT rr tt UU hU PP hP hSupport p p0 pp small
  let eA := tensorGridEquiv A k n
  let eB := tensorGridEquiv B k n
  let Uf (x : XX) (a : OO) := (UU x a).submatrix eA eA
  let Vf (f : XX→OO) (x : XX) := (V f x).submatrix eB eB
  let Rf := partyTensorPower (fun _ : Fin (k*n)=>R)
  have rf := flatten_actual_tensor_power R k n
  have W (x : XX) (f : XX→OO) (a : OO) (v : XX) :
      weight Rf (Uf x a) (Vf f v)=weight TT (UU x a) (V f v) := by
    exact Eq.trans
      (congrArg (fun M => weight M (Uf x a) (Vf f v)) rf.symm)
      (weight_reindex_equiv eA eB TT (UU x a) (V f v))
  refine ⟨⟨k*n,Nat.mul_pos kpos S.copies_pos,XX,XX→OO,OO,XX,Uf,Vf,
    fun x=>povm_reindex_equiv eA _ (hU x),fun f=>povm_reindex_equiv eB _ (pV f),
    Loses,?_,?_,?_,classical⟩⟩
  · intro x f a v
    rw [W]
    exact PPTActivationBorn.nonneg_weight TT rr _ _ ((hU x).1 _) ((pV f).1 _)
  · intro x f
    change (∑ a : OO,∑ v : XX,weight Rf (Uf x a) (Vf f v))=1
    simp only [W]
    exact PPTActivationBorn.sum_weight TT tt _ _ (hU x) (pV f)
  · intro x f a v e
    rw [W]
    exact perfect _ _ _ _ e

theorem activation_forward_actual
    (R : Matrix (A×B) (A×B) ℂ) (rp : R.PosSemidef) (rt : R.trace=1)
    (a : I→A→ℂ) (b : I→B→ℂ) (an : ∀ i,LeanSuite.PPTSlot.quadSize (a i)=1)
    (zeros : ∀ i,R*ᵥPPTProductKernel.tensor (a i) (b i)=0)
    (un : ProductListUnextendible a b) : Nonempty (ActualPerfectTensorGame R) := by
  let x : A→ℂ := fun _=>1
  let y : B→ℂ := fun _=>1
  have xn : x≠0 := by
    intro h
    have e := congrFun h (Classical.choice inferInstance)
    simp [x] at e
  have yn : y≠0 := by
    intro h
    have e := congrFun h (Classical.choice inferInstance)
    simp [y] at e
  obtain ⟨i,_⟩ := un x y xn yn
  letI : Nonempty I := ⟨i⟩
  obtain ⟨S⟩:=unextendible_zeros_give_actual_finite_tensor_steering R rp a b an zeros un
  exact actual_finite_tensor_steering_gives_perfect_game R rp rt S

#print axioms activation_forward_actual
end
end PPTActivationForward
