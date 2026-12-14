import Suite.PPTV24FlagBathLinear
import Suite.PPTV22TraceProjective
import Suite.PPTV22PaddedCertificate
namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators ComplexOrder
noncomputable section
variable {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
local notation "M" A => Matrix A A ℂ
local notation "L" A => (Matrix A A ℂ→ₗ[ℂ]Matrix A A ℂ)
local notation "C" A => Matrix (A×A) (A×A) ℂ
local notation "S" => A⊕B
local notation "J" => PPTChoi.choi

def flagEmbedLeft (X : C A) : C S :=
  fun p q => match p.1,p.2,q.1,q.2 with
    | .inl i,.inl j,.inl i',.inl j' => X (i,j) (i',j')
    | _,_,_,_ => 0

def flagEmbedRight (X : C B) : C S :=
  fun p q => match p.1,p.2,q.1,q.2 with
    | .inr i,.inr j,.inr i',.inr j' => X (i,j) (i',j')
    | _,_,_,_ => 0

def flagDiagLeft (p : S×S) : ℂ :=
  match p.1,p.2 with
  | .inl a,.inl b => if a=b then 1 else 0
  | _,_ => 0

def flagDiagRight (p : S×S) : ℂ :=
  match p.1,p.2 with
  | .inr a,.inr b => if a=b then 1 else 0
  | _,_ => 0

def flagCrossChoi (A B : Type) [DecidableEq A] [DecidableEq B] : Matrix ((A⊕B)×(A⊕B)) ((A⊕B)×(A⊕B)) ℂ :=
  pairOuter flagDiagLeft flagDiagRight+pairOuter flagDiagRight flagDiagLeft

theorem flagCrossChoi_herm : (flagCrossChoi A B).IsHermitian := by
  ext i j
  simp [flagCrossChoi,Matrix.conjTranspose_apply,pairOuter,star_add,star_mul',add_comm,mul_comm]

theorem restrict_flag_basis_left (p q : S) :
    (Matrix.stdBasisMatrix p q (1:ℂ)).submatrix Sum.inl Sum.inl =
    (match p,q with
    | .inl a,.inl b => Matrix.stdBasisMatrix a b 1
    | _,_ => 0 : Matrix A A ℂ) := by
  ext i j
  cases p <;> cases q <;> simp [Matrix.stdBasisMatrix]

theorem restrict_flag_basis_right (p q : S) :
    (Matrix.stdBasisMatrix p q (1:ℂ)).submatrix Sum.inr Sum.inr =
    (match p,q with
    | .inr a,.inr b => Matrix.stdBasisMatrix a b 1
    | _,_ => 0 : Matrix B B ℂ) := by
  ext i j
  cases p <;> cases q <;> simp [Matrix.stdBasisMatrix]

theorem flagBathMap_choi (G : L A) (H : L B) (w : ℂ) :
    J (flagBathMap G H w)=flagEmbedLeft (J G)+flagEmbedRight (J H)+w•flagCrossChoi A B := by
  ext ⟨i,j⟩ ⟨i',j'⟩
  cases i <;> cases i' <;> cases j <;> cases j' <;>
    simp only [PPTChoi.choi,Matrix.of_apply,flagBathMap_apply,flagBathEntries,
      restrict_flag_basis_left,restrict_flag_basis_right]
  all_goals simp [flagEmbedLeft,flagEmbedRight,flagCrossChoi,pairOuter,flagDiagLeft,
      flagDiagRight,Matrix.stdBasisMatrix,Matrix.smul_apply,smul_eq_mul,apply_ite (star:ℂ→ℂ),
      ite_and,ite_mul,mul_ite,eq_comm]
  all_goals split_ifs <;> simp_all

theorem flagEmbedLeft_psd (X : C A) (p : X.PosSemidef) : (flagEmbedLeft (B:=B) X).PosSemidef := by
  let K : Matrix (S×S) (A×A) ℂ := fun i j =>
    match i.1,i.2 with
    | .inl a,.inl b => if (a,b)=j then 1 else 0
    | _,_ => 0
  have e : K*X*Kᴴ=flagEmbedLeft (B:=B) X := by
    ext ⟨i,j⟩ ⟨i',j'⟩
    cases i <;> cases i' <;> cases j <;> cases j' <;>
      simp [K,Matrix.mul_apply,Matrix.conjTranspose_apply,flagEmbedLeft,apply_ite (star:ℂ→ℂ),
        ite_mul,mul_ite]
  rw [←e]
  exact p.mul_mul_conjTranspose_same K

theorem flagEmbedRight_psd (X : C B) (p : X.PosSemidef) : (flagEmbedRight (A:=A) X).PosSemidef := by
  let K : Matrix (S×S) (B×B) ℂ := fun i j =>
    match i.1,i.2 with
    | .inr a,.inr b => if (a,b)=j then 1 else 0
    | _,_ => 0
  have e : K*X*Kᴴ=flagEmbedRight (A:=A) X := by
    ext ⟨i,j⟩ ⟨i',j'⟩
    cases i <;> cases i' <;> cases j <;> cases j' <;>
      simp [K,Matrix.mul_apply,Matrix.conjTranspose_apply,flagEmbedRight,apply_ite (star:ℂ→ℂ),
        ite_mul,mul_ite]
  rw [←e]
  exact p.mul_mul_conjTranspose_same K

theorem flagEmbedLeft_pt (X : C A) : ptWord (flagEmbedLeft (B:=B) X)=flagEmbedLeft (B:=B) (ptWord X) := by
  ext ⟨i,j⟩ ⟨i',j'⟩
  cases i <;> cases i' <;> cases j <;> cases j' <;> rfl

theorem flagEmbedRight_pt (X : C B) : ptWord (flagEmbedRight (A:=A) X)=flagEmbedRight (A:=A) (ptWord X) := by
  ext ⟨i,j⟩ ⟨i',j'⟩
  cases i <;> cases i' <;> cases j <;> cases j' <;> rfl

#print axioms flagBathMap_choi
#print axioms flagEmbedLeft_psd
#print axioms flagEmbedRight_psd
end
end LeanSuite.PPTSlot
