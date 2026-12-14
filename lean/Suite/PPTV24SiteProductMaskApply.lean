import Suite.PPTV24SiteProductChosenChoi
import Suite.PPTV24SiteResetTensorRate
namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators ComplexOrder Kronecker
open LeanSuite.GlueV10 (marginalL)
noncomputable section
variable {I A R : Type} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A] [Nonempty A]
 [Fintype R] [DecidableEq R]
local notation "M" => Matrix A A ℂ
local notation "L" => M→ₗ[ℂ]M
local notation "H" => Matrix (R×(I→A)) (R×(I→A)) ℂ

theorem siteProductMask_apply (S : Finset I) (X : H) :
    amplifiedEndo (siteProductMap (fun i=>if i∈S then (LinearMap.id:L) else depolarizeMap)) X =
      siteResetMask S X := by
  ext p q
  let e := siteSplit (A:=A) S
  let K := {i // i∈S}→A
  let D := {i // i∉S}→A
  let c := (Fintype.card D:ℂ)⁻¹
  let f (a b : I→A) := X (p.1,a) (q.1,b) *
    if (e a).1=(e p.2).1 ∧ (e b).1=(e q.2).1 ∧ (e a).2=(e b).2 ∧ (e p.2).2=(e q.2).2 then c else 0
  change (∑ a,∑ b,X (p.1,a) (q.1,b)*
    siteProductChoi (fun i=>if i∈S then (LinearMap.id:L) else depolarizeMap) (a,p.2) (b,q.2))=_
  simp_rw [siteProductChoi_chosen_entry]
  change (∑ a,∑ b,f a b)=_
  have eq : (∑ a,∑ b,f a b)=∑ a : K×D,∑ b : K×D,f (e.symm a) (e.symm b) := by
    rw [←Equiv.sum_comp e.symm (fun a=>∑ b,f a b)]
    apply Finset.sum_congr rfl
    intro a _
    exact (Equiv.sum_comp e.symm (f (e.symm a))).symm
  rw [eq,Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  simp only [f,Equiv.apply_symm_apply]
  by_cases E : (e p.2).2=(e q.2).2
  · simp only [E,and_true,mul_ite,mul_zero]
    rw [Finset.sum_eq_single_of_mem (e p.2).1 (Finset.mem_univ _)]
    · simp only [true_and]
      have eqb (d : D) :
          (∑ b : K,∑ d' : D,
            if b=(e q.2).1 ∧ d=d' then X (p.1,e.symm ((e p.2).1,d)) (q.1,e.symm (b,d'))*c else 0)=
          X (p.1,e.symm ((e p.2).1,d)) (q.1,e.symm ((e q.2).1,d))*c := by
        rw [Finset.sum_eq_single_of_mem (e q.2).1 (Finset.mem_univ _)]
        · simp only [true_and]
          rw [Finset.sum_eq_single_of_mem d (Finset.mem_univ _)]
          · simp
          · intro j _ hn
            simp [Ne.symm hn]
        · intro b _ hb
          simp [hb]
      simp only [eqb,←Finset.sum_mul]
      change _ = siteSubsetMatrix S X (p.1,(e p.2).1) (q.1,(e q.2).1) *
        ((((Fintype.card D:ℝ)⁻¹:ℝ):ℂ)•(1:Matrix D D ℂ)) (e p.2).2 (e q.2).2
      rw [←E]
      simp only [Matrix.smul_apply,smul_eq_mul,Matrix.one_apply_eq,mul_one]
      have ce : (((Fintype.card D:ℝ)⁻¹:ℝ):ℂ)=c := by simp [c]
      rw [ce]
      rfl
    · intro b _ hb
      simp [hb]
  · simp [E,siteResetMask,siteReferenceSplit,e,Matrix.submatrix_apply,Matrix.kronecker_apply,
      Matrix.smul_apply,Matrix.one_apply,smul_eq_mul]

#print axioms siteProductMask_apply
end
end LeanSuite.PPTSlot
