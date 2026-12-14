import Suite.PPTV24ProbeTensorChannel
import Suite.PPTV15ChoiAssociative
namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators ComplexOrder Kronecker
open LeanSuite.GlueV10 (marginalR)
noncomputable section
variable {A B U V : Type} [Fintype A] [DecidableEq A] [Nonempty A]
  [Fintype B] [DecidableEq B] [Nonempty B] [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
local notation "C" => Matrix (A×B) (A×B) ℂ

theorem trialPower_marginalR (X : C) (hX : marginalR X=1) (n : ℕ) :
    marginalR (trialPower X n)=1 := by
  induction n with
  | zero =>
    have hA : Fintype.card (trialTower A 0)=1 := rfl
    ext i j
    have e : i=j := Subsingleton.elim (α:=Unit) i j
    subst j
    simp [marginalR,trialPower,hA]
  | succ n ih =>
    ext i j
    have e : marginalR (trialPower X (n+1)) i j =
        marginalR X i.1 j.1 * marginalR (trialPower X n) i.2 j.2 := by
      simp only [marginalR,trialPower,Finset.sum_mul,Finset.mul_sum]
      change (∑ x : A×trialTower A n, _)=_
      rw [Fintype.sum_prod_type]
      exact Finset.sum_comm
    rw [e,hX,ih]
    rw [←Matrix.one_kronecker_one (m:=B) (n:=trialTower B n)]
    rfl

theorem probeTensorChannel_unital (G : Matrix A A ℂ→ₗ[ℂ]Matrix B B ℂ) (h : G 1=1) (n : ℕ) :
    probeTensorChannel G n 1=1 := by
  rw [probeTensorChannel,actual_output_marginal]
  apply trialPower_marginalR
  have g : mapFromChoi (PPTChoi.choi G)=G := by
    apply choi_injective_actual
    rw [choi_mapFromChoi]
  rw [←actual_output_marginal,g,h]

theorem localEffectPull_separable (X : C) (Y : Matrix (U×V) (U×V) ℂ)
    (hX : productSeparable X) (hY : productSeparable Y) :
    productSeparable (Matrix.of (fun i j : (A×U)×(B×V) =>
      X (i.1.1,i.2.1) (j.1.1,j.2.1)*Y (i.1.2,i.2.2) (j.1.2,j.2.2))) := by
  rcases hX with ⟨n,a,b,w,hw,rfl⟩
  rcases hY with ⟨m,c,d,v,hv,rfl⟩
  let e := finProdFinEquiv (m:=n) (n:=m)
  refine ⟨n*m,fun k p => a (e.symm k).1 p.1*c (e.symm k).2 p.2,
    fun k p => b (e.symm k).1 p.1*d (e.symm k).2 p.2,
    fun k => w (e.symm k).1*v (e.symm k).2,
    fun k => mul_nonneg (hw _) (hv _),?_⟩
  ext i j
  simp only [Matrix.of_apply,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  let f (p : Fin n×Fin m) : ℂ :=
    ((w p.1:ℂ)*pairOuter (prodVec (a p.1) (b p.1)) (prodVec (a p.1) (b p.1)) (i.1.1,i.2.1) (j.1.1,j.2.1))*
    ((v p.2:ℂ)*pairOuter (prodVec (c p.2) (d p.2)) (prodVec (c p.2) (d p.2)) (i.1.2,i.2.2) (j.1.2,j.2.2))
  change (∑ p : Fin n,∑ q : Fin m,f (p,q))=_
  rw [←Fintype.sum_prod_type f]
  apply Fintype.sum_equiv e
  intro p
  simp only [Equiv.symm_apply_apply,f,Complex.ofReal_mul,prodVec,pairOuter,star_mul']
  ring

theorem trialPower_separable (X : C) (hX : productSeparable X) (n : ℕ) :
    productSeparable (trialPower X n) := by
  induction n with
  | zero =>
    exact ⟨1,fun _ _ => 1,fun _ _ => 1,fun _ => 1,fun _ => by norm_num,by
      ext i j
      simp [trialPower,prodVec,pairOuter]⟩
  | succ n ih =>
    exact localEffectPull_separable X (trialPower X n) hX ih

#print axioms trialPower_separable
#print axioms probeTensorChannel_unital
end
end LeanSuite.PPTSlot
