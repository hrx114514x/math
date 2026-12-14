import Suite.PPTActivationSeed
import Suite.PPTV23HSAdjoint
namespace PPTActivationRepresented
open LeanSuite.PPTSlot
open scoped Matrix ComplexOrder BigOperators
noncomputable section
set_option maxHeartbeats 2000000
variable {A B C D : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
  [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq D]

def jointLocalChoi (F : Matrix (A×C) (A×C) ℂ) (G : Matrix (B×D) (B×D) ℂ) :
    Matrix ((A×B)×(C×D)) ((A×B)×(C×D)) ℂ :=
  Matrix.of fun i j => F (i.1.1,i.2.1) (j.1.1,j.2.1)*G (i.1.2,i.2.2) (j.1.2,j.2.2)

def omegaProjector [DecidableEq B] : Matrix (B×B) (B×B) ℂ :=
  Matrix.of fun i j => if i.1=i.2 ∧ j.1=j.2 then 1 else 0

theorem omegaProjector_rank_one :
    (omegaProjector (B:=B)) =
      Matrix.of (fun i j : B×B => (if i.1=i.2 then 1 else 0 : ℂ) *
        star (if j.1=j.2 then 1 else 0 : ℂ)) := by
  ext i j
  by_cases h : i.1=i.2 <;> by_cases jh : j.1=j.2 <;> simp [omegaProjector,h,jh]

theorem actual_choi_transfer_of_rectangular_links
    (F : Matrix (A×B) (A×B) ℂ) (G : Matrix (B×C) (B×C) ℂ) :
    mapFromChoi (jointLocalChoi (swapParties F) G) (omegaProjector (B:=B)) =
      PPTChoi.choi ((mapFromChoi G).comp (mapFromChoi F)) := by
  classical
  rw [choi_prepend_actual]
  ext i j
  simp only [mapFromChoi, LinearMap.coe_mk,AddHom.coe_mk,Matrix.of_apply,omegaProjector,jointLocalChoi,swapParties,
    Matrix.submatrix_apply,Prod.swap_prod_mk, Fintype.sum_prod_type, entryContract]
  simp [and_comm, ite_and, ite_mul, Finset.sum_ite_eq']

theorem swapParties_outputPT_psd (X : Matrix (A×B) (A×B) ℂ) (h : (ptWord X).PosSemidef) :
    (ptWord (swapParties X)).PosSemidef := by
  exact swapParties_psd (ptWord X)ᵀ h.transpose

theorem mapFromChoi_swap_is_transpose_hs_adjoint
    (F : Matrix (A×B) (A×B) ℂ) (hF : F.IsHermitian) (M : Matrix B B ℂ) :
    mapFromChoi (swapParties F) M = (mapFromChoi (hsAdjointChoi F) Mᵀ)ᵀ := by
  ext i j
  simp only [mapFromChoi,LinearMap.coe_mk,AddHom.coe_mk,Matrix.of_apply,Matrix.transpose_apply,
    hsAdjointChoi,swapParties,Matrix.map_apply,Matrix.submatrix_apply,Prod.swap_prod_mk]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  have eq := congrFun (congrFun hF.eq (i,b)) (j,a)
  exact congrArg (fun z=>M b a*z) eq.symm

#print axioms actual_choi_transfer_of_rectangular_links
#print axioms mapFromChoi_swap_is_transpose_hs_adjoint
end
end PPTActivationRepresented
