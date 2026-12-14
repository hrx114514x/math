import Suite.PPTV24SiteSubsetMarginals
import Suite.PPTV24ProbeTensorChannel
import Suite.PPTV24IndependentTensorMixture
namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators ComplexOrder Kronecker
noncomputable section
variable {I A : Type} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A] [Nonempty A]
local notation "M" => Matrix A A ℂ
local notation "L" => M→ₗ[ℂ]M
local notation "J" => Matrix ((I→A)×(I→A)) ((I→A)×(I→A)) ℂ
def siteProductChoi (G : I→L) : J :=
  fun p q => ∏ i,PPTChoi.choi (G i) (p.1 i,p.2 i) (q.1 i,q.2 i)

def siteProductMap (G : I→L) := mapFromChoi (siteProductChoi G)

def siteResetChannel (u : ℝ) : L := (u:ℂ)•LinearMap.id+((1-u:ℝ):ℂ)•depolarizeMap

theorem siteProductChoi_reset_expand (u : ℝ) :
    siteProductChoi (I:=I) (fun _ => (siteResetChannel u:L)) =
     ∑ bits : I→Bool,(retainProb u bits:ℂ)•
       siteProductChoi (fun i=>if bits i then LinearMap.id else depolarizeMap) := by
  ext p q
  let K (i : I) (b : Bool) : ℂ :=
    ((if b then u else 1-u:ℝ):ℂ)*
      PPTChoi.choi (if b then (LinearMap.id:L) else depolarizeMap)
        (p.1 i,p.2 i) (q.1 i,q.2 i)
  have H (i : I) :
    PPTChoi.choi (siteResetChannel u : L) (p.1 i,p.2 i) (q.1 i,q.2 i)=∑ b,K i b := by
    simp [K,Fintype.sum_bool,siteResetChannel,PPTChoi.choi,add_comm,Matrix.stdBasisMatrix,Matrix.of_apply]
  simp only [siteProductChoi,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,H,Fintype.prod_sum K]
  apply Finset.sum_congr rfl
  intro bits _
  simp only [K,Finset.prod_mul_distrib,retainProb, Complex.ofReal_prod]

theorem product_delta {D : Type} [Fintype D] (x y : D→A) :
    (∏ i, if x i=y i then (1:ℂ) else 0) = if x=y then 1 else 0 := by
  classical
  by_cases h : x=y
  · subst y
    simp
  · obtain ⟨i,e⟩ : ∃ i, x i≠y i := by
      by_contra! e
      exact h (funext e)
    rw [if_neg h]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg e)

#print axioms siteProductChoi_reset_expand
end
end LeanSuite.PPTSlot
