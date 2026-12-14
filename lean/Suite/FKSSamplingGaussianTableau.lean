import Suite.FKSSamplingGaussianBorderMinor
import Suite.FKSSamplingExecutableNull

namespace FKS
open scoped BigOperators Matrix
set_option linter.unusedSectionVars false
set_option maxHeartbeats 4700000
variable {I E P : Type} [DecidableEq P] [Fintype P]

/-- A forward tableau is the original bounded matrix after cancelling
its previous pivot columns by combinations of the original pivot rows. -/
structure SamplingGaussianTableau (A : I→E→ℤ) (T : I→E→ℚ) (P : Type)
    [DecidableEq P] [Fintype P] where
  pivotRow : P→I
  pivotCol : P→E
  multiplier : I→P→ℚ
  nonzeroMinor : (Matrix.of (fun i j=>A (pivotRow i) (pivotCol j))).det≠0
  reduced : ∀ i e,T i e=(A i e:ℚ)-∑ j,multiplier i j*(A (pivotRow j) e:ℚ)
  cancelled : ∀ i j,T i (pivotCol j)=0

namespace SamplingGaussianTableau

variable {A : I→E→ℤ} {T : I→E→ℚ}

def pivotMinor (H : SamplingGaussianTableau A T P) : Matrix P P ℤ :=
  Matrix.of fun i j=>A (H.pivotRow i) (H.pivotCol j)

/-- Every forward-tableau value, including an accepted pivot, is a
bordered minor divided by the previous nonzero pivot minor. -/
theorem entry_minor (H : SamplingGaussianTableau A T P) (i : I) (e : E) :
    T i e=((samplingBorderMinor H.pivotMinor (fun j=>A (H.pivotRow j) e)
      (fun j=>A i (H.pivotCol j)) (A i e)).det:ℚ)/(H.pivotMinor.det:ℚ) := by
  rw [H.reduced]
  apply sampling_gaussian_border_minor _ _ _ _ _ H.nonzeroMinor
  intro j
  have HH := H.reduced i (H.pivotCol j)
  rw [H.cancelled] at HH
  change (∑ k,H.multiplier i k*(A (H.pivotRow k) (H.pivotCol j):ℚ))=(A i (H.pivotCol j):ℚ)
  linarith only [HH]

/-- Initial tableau carries no pivot rows and the determinant of its
empty pivot minor is one. -/
def initial (A : I→E→ℤ) :
    SamplingGaussianTableau A (fun i e=>(A i e:ℚ)) Empty where
  pivotRow := Empty.elim
  pivotCol := Empty.elim
  multiplier := fun _=>Empty.elim
  nonzeroMinor := by simp
  reduced := by intro i e; simp
  cancelled := by intro _ j; exact j.elim

/-- One literal row-elimination update preserves the certificate. The
new square pivot minor is the old minor bordered by the chosen original
row and column; its determinant is the old determinant times the
nonzero actual pivot value. -/
def step (H : SamplingGaussianTableau A T P) (p : I) (c : E) (hp : T p c≠0) :
    SamplingGaussianTableau A (fun i=>samplingRowEliminate c (T p) (T i)) (P⊕Unit) where
  pivotRow := Sum.elim H.pivotRow (fun _=>p)
  pivotCol := Sum.elim H.pivotCol (fun _=>c)
  multiplier := fun i=>Sum.elim
    (fun j=>H.multiplier i j-(T i c/T p c)*H.multiplier p j) (fun _=>T i c/T p c)
  nonzeroMinor := by
    have HM : Matrix.of (fun i j : P⊕Unit=>
        A (i.elim H.pivotRow (fun _=>p)) (j.elim H.pivotCol (fun _=>c))) =
        samplingBorderMinor H.pivotMinor (fun j=>A (H.pivotRow j) c)
          (fun j=>A p (H.pivotCol j)) (A p c) := by
      ext i j
      cases i <;> cases j <;> rfl
    rw [HM]
    intro hZero
    apply hp
    rw [H.entry_minor p c,hZero,Int.cast_zero,zero_div]
  reduced := by
    intro i e
    let z := T i c/T p c
    change T i e-z*T p e=(A i e:ℚ)-
      ∑ j : P⊕Unit,(j.elim (fun k=>H.multiplier i k-z*H.multiplier p k) (fun _=>z))*
        (A (j.elim H.pivotRow (fun _=>p)) e:ℚ)
    rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl,Sum.elim_inr,Fintype.sum_unique]
    rw [H.reduced i e,H.reduced p e]
    have HSum : (∑ j : P,(H.multiplier i j-z*H.multiplier p j)*(A (H.pivotRow j) e:ℚ))=
        (∑ j : P,H.multiplier i j*(A (H.pivotRow j) e:ℚ))-
        z*(∑ j : P,H.multiplier p j*(A (H.pivotRow j) e:ℚ)) := by
      rw [Finset.mul_sum,← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro j _
      ring
    rw [HSum]
    ring
  cancelled := by
    intro i j
    cases j with
    | inl j =>
      change T i (H.pivotCol j)-T i c/T p c*T p (H.pivotCol j)=0
      rw [H.cancelled,H.cancelled,mul_zero,sub_zero]
    | inr j =>
      change T i c-T i c/T p c*T p c=0
      rw [div_mul_cancel₀ _ hp,sub_self]

#print axioms entry_minor
#print axioms step
end SamplingGaussianTableau
end FKS
