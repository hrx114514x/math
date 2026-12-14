import Suite.FranklV22YZExteriorActualPaidMarkSum
import Suite.FranklV22YZExteriorActualS5LiteralTelescope

namespace FranklV22YZExteriorActualPhysicalOverflowBudget
open Finset FranklV22YZExteriorActualPhysicalMarkedReceipt FranklV22YZLateS30LiteralPrefix
open FranklV22YZReceiptFuture (literalPre literalWord face mi cond)
open scoped BigOperators
open Classical
variable {A : Type*} [Fintype A]

/-- Same original exterior observations as the priced physical ν terms. -/
noncomputable def actualExteriorLambda {M N : ℕ} (p : A→ℝ)
    (H : A→Fin M→Bool) (X : A→Fin N→Bool) : ℝ :=
  let w : A×A→ℝ := fun a=>p a.1*p a.2
  let hi := fun a : A×A=>(H a.1,H a.2)
  let bits := fun j (a : A×A)=>(X a.1 j,X a.2 j)
  let K := fun a : A×A=>countPrefix (H a.1) (H a.2)
  let Z := fun a : A×A=>fun j=>face (bits j a)
  cond w Z K - ∑ i∈range N,cond w (fun a=>face (literalWord N i bits a)) (literalPre N i hi bits)

noncomputable def actualExteriorIota {M N : ℕ} (p : A→ℝ)
    (H : A→Fin M→Bool) (X : A→Fin N→Bool) : ℝ :=
  let w : A×A→ℝ := fun a=>p a.1*p a.2
  let hi := fun a : A×A=>(H a.1,H a.2)
  let bits := fun j (a : A×A)=>(X a.1 j,X a.2 j)
  let K := fun a : A×A=>countPrefix (H a.1) (H a.2)
  let Z := fun a : A×A=>fun j=>face (bits j a)
  mi w Z (literalPre N 0 hi bits) K

theorem actual_exterior_receipt_fin_telescope {M N : ℕ}
    (p : A→ℝ) (p0 : ∀ a,0≤p a) (p1 : ∑ a,p a=1)
    (H : A→Fin M→Bool) (X : A→Fin N→Bool) (d : A×A) :
    (∑ i : Fin N,physicalν p (actualArmPre H X i.val) H X d i)=
      actualExteriorLambda p H X-actualExteriorIota p H X := by
  have T := actual_S5_original_nu_telescope p p0 p1 H X d
  dsimp only at T
  unfold actualExteriorLambda actualExteriorIota
  calc
    _ = ∑ i : Fin N,actualNuAt p H X d i.val := by
      apply sum_congr rfl
      intro i _
      simp [actualNuAt,i.isLt]
    _ = ∑ i∈range N,actualNuAt p H X d i := Fin.sum_univ_eq_sum_range _ _
    _ = _ := T

/-- B.6 on the literal sequence: the receipt equality is proved, not an
extra hypothesis. The other visible ledger amounts are not certified here. -/
theorem actual_original_B6_paid_from_telescope {M N : ℕ}
    (p : A→ℝ) (p0 : ∀ a,0≤p a) (p1 : ∑ a,p a=1)
    (H : A→Fin M→Bool) (X : A→Fin N→Bool) (d : A×A)
    (tier : Fin N→MarkTier) (S : Fin N→ℝ) (B DE refund : ℝ) :
    let pre := fun i : Fin N=>actualArmPre H X i.val
    let c := fun i=>actualSelectedPrice p (pre i) X i (tier i)
    let stock := fun i=>actualSelectedStock p (pre i) X i (tier i)
    let L := fun i=>literalS10Charge p (pre i) H X d i
    let lam := actualExteriorLambda p H X
    let ι := actualExteriorIota p H X
    (∑ i : Fin N,(S i+0.97*stock i))+(B-2.47-0.97*6.121807717454)*lam+0.97*6.121807717454*ι+
      0.97*(∑ i,(6.121807717454-c i)*physicalν p (pre i) H X d i)+DE+refund ≤
      (∑ i : Fin N,(S i+0.97*(L i/8)))+(B-2.47)*lam+DE+refund := by
  exact actual_exterior_mark_sum_paid p p0 p1 (fun i=>actualArmPre H X i.val) H X d
    tier S B (actualExteriorLambda p H X) (actualExteriorIota p H X) DE refund
    (actual_exterior_receipt_fin_telescope p p0 p1 H X d)

end FranklV22YZExteriorActualPhysicalOverflowBudget
#print axioms FranklV22YZExteriorActualPhysicalOverflowBudget.actual_original_B6_paid_from_telescope
