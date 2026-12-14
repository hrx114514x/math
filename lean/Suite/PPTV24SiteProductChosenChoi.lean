import Suite.PPTV24SiteProductChoi
namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators ComplexOrder Kronecker
noncomputable section
set_option maxHeartbeats 2500000
variable {I A : Type} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A] [Nonempty A]
local notation "M" => Matrix A A ℂ
local notation "L" => M→ₗ[ℂ]M

theorem resetChoi_depol_entry (a b p q : A) :
    PPTChoi.choi (depolarizeMap : L) (a,p) (b,q)=
      if a=b ∧ p=q then (Fintype.card A:ℂ)⁻¹ else 0 := by
  rw [depolarizeMap_choi]
  simp only [Matrix.smul_apply,smul_eq_mul, Matrix.one_apply,Prod.ext_iff]
  split_ifs <;> simp

theorem siteProductChoi_chosen_entry (S : Finset I) (x y p q : I→A) :
    siteProductChoi (fun i=>if i∈S then (LinearMap.id:L) else depolarizeMap) (x,p) (y,q)=
      if ((siteSplit S) x).1=((siteSplit S) p).1 ∧ ((siteSplit S) y).1=((siteSplit S) q).1 ∧
        ((siteSplit S) x).2=((siteSplit S) y).2 ∧ ((siteSplit S) p).2=((siteSplit S) q).2
      then (Fintype.card ({i // i∉S}→A):ℂ)⁻¹ else 0 := by
  let f (i : I) :=
    PPTChoi.choi (if i∈S then (LinearMap.id:L) else depolarizeMap) (x i,p i) (y i,q i)
  change (∏ i,f i)=_
  rw [← Fintype.prod_subtype_mul_prod_subtype (·∈S) f]
  have a (i : {i // i∈S}) : f i.1 =
      (if x i.1=p i.1 then (1:ℂ) else 0)*(if y i.1=q i.1 then 1 else 0) := by
    dsimp [f]
    rw [if_pos i.2]
    simp only [PPTChoi.choi,LinearMap.id_apply,Matrix.stdBasisMatrix,Matrix.of_apply]
    by_cases g : x i.1=p i.1 <;> by_cases h : y i.1=q i.1 <;> simp [g,h]
  have b (i : {i // i∉S}) : f i.1 = (Fintype.card A:ℂ)⁻¹*
      (if x i.1=y i.1 then (1:ℂ) else 0)*(if p i.1=q i.1 then 1 else 0) := by
    dsimp [f]
    rw [if_neg i.2,resetChoi_depol_entry]
    by_cases g : x i.1=y i.1 <;> by_cases h : p i.1=q i.1 <;> simp [g,h]
  simp_rw [a,b,Finset.prod_mul_distrib,product_delta,Finset.prod_const,Finset.card_univ]
  rw [Fintype.card_fun,Nat.cast_pow,inv_pow]
  change _ = if ((siteSplit S) x).1=((siteSplit S) p).1 ∧ ((siteSplit S) y).1=((siteSplit S) q).1 ∧
        ((siteSplit S) x).2=((siteSplit S) y).2 ∧ ((siteSplit S) p).2=((siteSplit S) q).2 then _ else _
  change _ = if ((fun i : {i // i∈S}=>x i.1)=(fun i=>p i.1)) ∧
    ((fun i : {i // i∈S}=>y i.1)=(fun i=>q i.1)) ∧
    ((fun i : {i // i∉S}=>x i.1)=(fun i=>y i.1)) ∧
    ((fun i : {i // i∉S}=>p i.1)=(fun i=>q i.1)) then _ else _
  split_ifs <;> simp_all

#print axioms siteProductChoi_chosen_entry
end
end LeanSuite.PPTSlot
