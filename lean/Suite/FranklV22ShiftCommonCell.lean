import Suite.FranklV22ShiftTwoPointMin
import Suite.FranklV22ShiftTwoAtomLift

namespace FranklV22ShiftCommonCell
open Finset FranklV22ShiftExtremeSupport FranklV22ShiftTwoPointMin FranklV22ShiftKernel
open FranklV22ShiftEntropyConcave FranklV22ShiftTwoAtomLift
variable {J C : Type*} [Fintype J] [DecidableEq J] [Fintype C]

/-- Actual finite common-cell law: geometric pair tests are the only
minorant premises; no support-card bound on the original forecasts. -/
theorem cell_minorant (x L p : J→ℝ) (k m : ℝ)
    (hx : ∀ i,0≤x i ∧ x i≤1) (hp : p∈meanSimplex x m) :
    let f := fun z => h z-k*z
    (∀ i,0≤f (x i*x i)-L i) →
    (∀ i j, f (x i*x i)+f (x j*x j)-2*f (x i*x j) ≤
      (Real.sqrt (f (x i*x i)-L i)+Real.sqrt (f (x j*x j)-L j))^2) →
    0≤functional f x L p := by
  dsimp only
  intro hd hc
  obtain ⟨q,hq,hsize,hmin⟩ := exists_two_point_min x L p k m hx hp
  exact (two_atom_lift _ x L q hq.1 hq.2.1 hsize hd hc).trans (hmin p hp)

/-- Average the actual fixed-mean argument over any finite public trace. -/
theorem averaged_minorant (x L : J→ℝ) (p : C→J→ℝ) (w m : C→ℝ) (k : ℝ)
    (hx : ∀ i,0≤x i ∧ x i≤1) (hp : ∀ c,p c∈meanSimplex x (m c)) (hw : ∀ c,0≤w c) :
    let f := fun z => h z-k*z
    (∀ i,0≤f (x i*x i)-L i) →
    (∀ i j, f (x i*x i)+f (x j*x j)-2*f (x i*x j) ≤
      (Real.sqrt (f (x i*x i)-L i)+Real.sqrt (f (x j*x j)-L j))^2) →
    0≤∑ c,w c*functional f x L (p c) := by
  dsimp only
  intro hd hc
  exact sum_nonneg (fun c _ => mul_nonneg (hw c) (cell_minorant x L (p c) k (m c) hx (hp c) hd hc))

end FranklV22ShiftCommonCell
#print axioms FranklV22ShiftCommonCell.averaged_minorant
