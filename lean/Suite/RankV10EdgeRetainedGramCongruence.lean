import Suite.RankV10EdgeProductFreeTransport
import Suite.RankV10EdgeRetainedLocalRanks
namespace PPTRank
open LeanSuite.GlueV10
open scoped Matrix ComplexOrder Kronecker InnerProductSpace BigOperators
set_option maxHeartbeats 1200000

/-- The retained Gram pullback is a literal injective rectangular local
congruence of the smaller core matrix. -/
theorem retained_gram_is_local_injective_congruence
    {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L] [DecidableEq K] [DecidableEq L]
    {A B U V E : Type}
    [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
    [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (a : Basis I ℂ A) (b : Basis J ℂ B) (u : Basis K ℂ U) (v : Basis L ℂ V)
    (p : A→ₗ[ℂ]U) (q : B→ₗ[ℂ]V) (ep : U→ₗ[ℂ]A) (eq : V→ₗ[ℂ]B)
    (hp : ∀ x,p (ep x)=x) (hq : ∀ y,q (eq y)=y)
    (D : U→ₗ[ℂ]V→ₗ[ℂ]E) :
    ∃ (S : Matrix I K ℂ) (T : Matrix J L ℂ)
      (Si : Matrix K I ℂ) (Ti : Matrix L J ℂ), Si*S=1 ∧ Ti*T=1 ∧
      actualGramMatrix (fun p' : I×J => D (p (a p'.1)) (q (b p'.2))) =
      localCongr S T (actualGramMatrix (fun p' : K×L => D (u p'.1) (v p'.2))) := by
  classical
  let S : Matrix I K ℂ := fun i k => star (u.equivFun (p (a i)) k)
  let T : Matrix J L ℂ := fun j l => star (v.equivFun (q (b j)) l)
  let Si : Matrix K I ℂ := fun k i => star (a.equivFun (ep (u k)) i)
  let Ti : Matrix L J ℂ := fun l j => star (b.equivFun (eq (v l)) j)
  have hs (i : K) : ∑ j : I, a.equivFun (ep (u i)) j • p (a j)=u i := by
    rw [←funext fun j => p.map_smul _ _,←map_sum,a.sum_equivFun,hp]
  have ht (i : L) : ∑ j : J, b.equivFun (eq (v i)) j • q (b j)=v i := by
    rw [←funext fun j => q.map_smul _ _,←map_sum,b.sum_equivFun,hq]
  have eqS : Si*S=1 := by
    ext i j
    have H := congrArg (fun z => u.equivFun z j) (hs i)
    simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Basis.equivFun_self,
      Pi.single_apply] at H
    change ∑ k, star (a.equivFun (ep (u i)) k)*star (u.equivFun (p (a k)) j)=_
    calc
      _ = ∑ k, (starRingEnd ℂ) (a.equivFun (ep (u i)) k*u.equivFun (p (a k)) j) := by
        apply Finset.sum_congr rfl
        intro k _
        change _=star (a.equivFun (ep (u i)) k*u.equivFun (p (a k)) j)
        rw [star_mul,mul_comm]
      _ = _ := by rw [←map_sum,H]; by_cases e : i=j <;> simp [e,Matrix.one_apply]
  have eqT : Ti*T=1 := by
    ext i j
    have H := congrArg (fun z => v.equivFun z j) (ht i)
    simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Basis.equivFun_self,
      Pi.single_apply] at H
    change ∑ k, star (b.equivFun (eq (v i)) k)*star (v.equivFun (q (b k)) j)=_
    calc
      _ = ∑ k, (starRingEnd ℂ) (b.equivFun (eq (v i)) k*v.equivFun (q (b k)) j) := by
        apply Finset.sum_congr rfl
        intro k _
        change _=star (b.equivFun (eq (v i)) k*v.equivFun (q (b k)) j)
        rw [star_mul,mul_comm]
      _ = _ := by rw [←map_sum,H]; by_cases e : i=j <;> simp [e,Matrix.one_apply]
  refine ⟨S,T,Si,Ti,eqS,eqT,?_⟩
  have expanded (x : U) (y : V) :
    D x y=∑ k : K×L, (u.equivFun x k.1*v.equivFun y k.2) • D (u k.1) (v k.2) := by
    symm
    rw [Fintype.sum_prod_type]
    have h : D x y = D (∑ i,u.equivFun x i • u i) (∑ j,v.equivFun y j • v j) := by
      rw [u.sum_equivFun,v.sum_equivFun]
    rw [h]
    simp only [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,Finset.smul_sum,smul_smul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro i _
    rw [mul_comm (u.equivFun x i)]
  ext x y
  rw [localCongr_expand]
  change ⟪D (p (a x.1)) (q (b x.2)),D (p (a y.1)) (q (b y.2))⟫_ℂ = _
  rw [expanded (p (a x.1)) (q (b x.2)),expanded (p (a y.1)) (q (b y.2)),sum_inner]
  simp only [inner_sum]
  conv_rhs => rw [Fintype.sum_prod_type]
  simp only [inner_smul_left,inner_smul_right,star_mul,star_star]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  simp only [S,T,actualGramMatrix,Matrix.of_apply,starRingEnd_apply,star_mul,star_star]
  ring

#print axioms retained_gram_is_local_injective_congruence
end PPTRank
