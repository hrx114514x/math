import Suite.FranklV22ShiftCommonCell
import Suite.FranklV22YZEarlyRawTransfer

namespace FranklV22YZLateTwoRootRaw
open Real Set Finset
open scoped BigOperators
open FranklV10MaskedConstants (bitEntropy)
open FranklV22YZEarlyRawTransfer (bitEntropy_eq_bin)
open FranklV22YZEarlyTangent (A0)

noncomputable def Bk (k x : ℝ) := bitEntropy x-k*x
noncomputable def rRaw (k d t x : ℝ) := if x<d then |sqrt (Bk k (x*x))-t| else 0
noncomputable def ellRaw (k d t x : ℝ) := Bk k (x*x)-(rRaw k d t x)^2

theorem raw_actual_cell_minorant {I : Type*} [Fintype I]
    (k d t c : ℝ) (p x : I→ℝ)
    (p0 : ∀ i,0≤p i) (hp : ∑ i,p i=1) (hc : ∑ i,p i*x i=c)
    (hx : ∀ i,x i∈Icc (0:ℝ) 1)
    (cross : ∀ x y : ℝ,x∈Set.Icc (0:ℝ) 1→y∈Set.Icc (0:ℝ) 1→
      Bk k (x*x)+Bk k (y*y)-2*Bk k (x*y)≤(rRaw k d t x+rRaw k d t y)^2) :
    (∑ i,p i*ellRaw k d t (x i))≤∑ i,p i*(∑ j,p j*Bk k (x i*x j)) := by
  classical
  have E (z : ℝ) : FranklV22ShiftEntropyConcave.h z-k*z=Bk k z := by
    simp only [Bk,bitEntropy_eq_bin,FranklV22ShiftLateScalar.h_eq_bin]
  have H := FranklV22ShiftCommonCell.cell_minorant x (fun i=>ellRaw k d t (x i)) p k c hx ⟨p0,hp,hc⟩
  simp only [E] at H
  have D (i : I) : Bk k (x i*x i)-ellRaw k d t (x i)=(rRaw k d t (x i))^2 := by
    unfold ellRaw
    ring
  simp only [D,sq_nonneg,sqrt_sq_eq_abs,abs_of_nonneg (abs_nonneg _)] at H
  have N (z : ℝ) : 0≤rRaw k d t z := by unfold rRaw; split <;> positivity
  have Q := H (fun _=>True.intro) (fun i j=>by simpa only [abs_of_nonneg (N _)] using cross (x i) (x j) (hx i) (hx j))
  unfold FranklV22ShiftKernel.functional at Q
  have M (i : I) : (∑ j,p i*p j*Bk k (x i*x j))=p i*(∑ j,p j*Bk k (x i*x j)) := by
    simp only [mul_assoc,Finset.mul_sum]
  simpa only [M] using sub_nonneg.mp Q

noncomputable def priceRaw (k d m a x : ℝ) :=
  if x<d then 2*a*sqrt (A0 (x*x)-k)
  else x*(A0 (x*x)-k)/m+m*a^2/x

theorem raw_price_identity {k d m a x : ℝ} (m0 : 0<m) (x0 : 0<x)
    (hBk : x<d→0≤Bk k (x*x)) :
    m*x*priceRaw k d m a x=ellRaw k d (m*a) x+(m*a)^2 := by
  have E : Bk k (x*x)=x^2*(A0 (x*x)-k) := by
    unfold Bk A0
    field_simp [x0.ne']
    ring
  by_cases D : x<d
  · have P : 0≤A0 (x*x)-k := by
      have G := hBk D
      rw [E] at G
      exact nonneg_of_mul_nonneg_right G (pow_pos x0 _)
    have S : sqrt (Bk k (x*x))=x*sqrt (A0 (x*x)-k) := by
      rw [E,sqrt_mul (sq_nonneg x),sqrt_sq x0.le]
    have T := sq_sqrt (hBk D)
    unfold priceRaw ellRaw rRaw
    rw [if_pos D,if_pos D,sq_abs]
    calc
      _ = 2*m*a*sqrt (Bk k (x*x)) := by rw [S]; ring
      _ = _ := by linear_combination T
  · unfold priceRaw ellRaw rRaw
    rw [if_neg D,if_neg D,E]
    field_simp [m0.ne',x0.ne']
    ring

end FranklV22YZLateTwoRootRaw
#print axioms FranklV22YZLateTwoRootRaw.raw_actual_cell_minorant
#print axioms FranklV22YZLateTwoRootRaw.raw_price_identity
