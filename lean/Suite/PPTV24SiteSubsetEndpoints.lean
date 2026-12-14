import Suite.PPTV24SiteResetEntropy
namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators ComplexOrder Kronecker
open LeanSuite.GlueV10 (marginalL)
noncomputable section
variable {I A R : Type} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A] [Nonempty A]
 [Fintype R] [DecidableEq R]
local notation "H" => Matrix (R×(I→A)) (R×(I→A)) ℂ

theorem singletonSite_zeroDeficit {B : Type} [Fintype B] [DecidableEq B] [Unique B]
    (X : Matrix (R×B) (R×B) ℂ) (p : X.PosSemidef) :
    referenceEntropyDeficit X p=0 := by
  let e : R×B≃R :=
    ⟨Prod.fst,fun r=>(r,default),fun y=>Prod.ext rfl (Unique.eq_default y.2).symm,fun _=>rfl⟩
  have eq : entropySquareReindex e X=marginalL X := by
    ext r s
    change X (r,default) (s,default) = ∑ b,X (r,b) (s,b)
    rw [Fintype.sum_unique]
  have hX : (entropySquareReindex e X).PosSemidef := p.submatrix _
  have h := (vonNeumannSpectral_congr _ _ eq hX.1 (spectral_ref_marginal_psd X p).1).symm.trans
    (entropySquareReindex_entropy e X p.1 hX.1)
  unfold referenceEntropyDeficit
  rw [h,Fintype.card_unique,Nat.cast_one,Real.log_one,zero_add,sub_self]

def uniqueEmptySiteFunctions {B : Type} [Nonempty B] {E : Type} [IsEmpty E] : Unique (E→B) :=
  ⟨⟨fun _=>Classical.choice inferInstance⟩,fun f=>funext (fun e=>isEmptyElim e)⟩

theorem siteSubset_empty_deficit (X : H) (p : X.PosSemidef) :
    referenceEntropyDeficit (siteSubsetMatrix ∅ X) (siteSubsetMatrix_psd ∅ X p)=0 := by
  letI : IsEmpty {i : I // i∈(∅:Finset I)} := ⟨fun i=>Finset.not_mem_empty i.1 i.2⟩
  letI := uniqueEmptySiteFunctions (B:=A) (E:={i : I // i∈(∅:Finset I)})
  apply singletonSite_zeroDeficit

theorem siteResetMask_univ (X : H) : siteResetMask (Finset.univ : Finset I) X=X := by
  let J := {i : I // i∉(Finset.univ:Finset I)}→A
  letI : IsEmpty {i : I // i∉(Finset.univ:Finset I)} := ⟨fun i=>i.2 (Finset.mem_univ _)⟩
  letI : Unique J := uniqueEmptySiteFunctions
  let e := siteReferenceSplit (A:=A) (R:=R) (Finset.univ : Finset I)
  ext p q
  have hp : (e p).2=default := Unique.eq_default _
  have hq : (e q).2=default := Unique.eq_default _
  have cp : e.symm ((e p).1,default)=p := by rw [←hp,Prod.eta,e.symm_apply_apply]
  have cq : e.symm ((e q).1,default)=q := by rw [←hq,Prod.eta,e.symm_apply_apply]
  change (siteSubsetMatrix Finset.univ X (e p).1 (e q).1)*
      ((((Fintype.card J:ℝ)⁻¹:ℝ):ℂ)•(1:Matrix J J ℂ)) (e p).2 (e q).2 = X p q
  rw [Fintype.card_unique,hp,hq]
  simp only [Nat.cast_one,inv_one,Complex.ofReal_one,one_smul,Matrix.one_apply_eq,mul_one]
  change (∑ j : J,X (e.symm ((e p).1,j)) (e.symm ((e q).1,j)))=X p q
  rw [Fintype.sum_unique,cp,cq]

theorem siteSubset_univ_deficit (X : H) (p : X.PosSemidef) (t : X.trace.re=1) :
    referenceEntropyDeficit (siteSubsetMatrix Finset.univ X) (siteSubsetMatrix_psd _ X p)=
      referenceEntropyDeficit X p := by
  rw [←siteResetMask_deficit _ X p t]
  have eq (Y Z : H) (e : Y=Z) (hY : Y.PosSemidef) (hZ : Z.PosSemidef) :
      referenceEntropyDeficit Y hY=referenceEntropyDeficit Z hZ := by
    subst Z
    rfl
  exact eq _ _ (siteResetMask_univ X) _ _

#print axioms siteSubset_empty_deficit
#print axioms siteSubset_univ_deficit
end
end LeanSuite.PPTSlot
