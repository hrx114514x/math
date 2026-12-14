import Suite.PPTV23ReversibleDiagonalIndependence
import Suite.PPTV23ReversibleOffSite
import Suite.PPTV23ReversibleExponentCPTP
import Suite.PPTV23PositiveOpen
import Suite.PPTV23PTTail

namespace LeanSuite.PPTSlot
open Filter
open scoped Matrix BigOperators Topology
noncomputable section
variable {I A : Type} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]
local notation "V" => (Σ _ : I,A)
local notation "K" => (V×V)
local notation "M" => Matrix V V ℂ
local notation "C" => Matrix K K ℂ
local notation "J" => PPTChoi.choi
local notation "Local" => Matrix A A ℂ→ₗ[ℂ]Matrix A A ℂ

def fullyDephasedChoi (q : I→I→ℝ) (G : I→I→Local) (t : ℝ) : C :=
  fun p r => if p.2.1=r.2.1 then J (expGenerator (reversibleJumpGenerator q G 0) t) p r else 0

theorem reversible_dephase_choi_limit (q : I→I→ℝ) (G : I→I→Local) (t : ℝ) (tt : 0<t) :
    Tendsto (fun d : ℝ => J (expGenerator (reversibleJumpGenerator q G d) t))
      atTop (𝓝 (fullyDephasedChoi q G t)) := by
  apply tendsto_pi_nhds.mpr
  intro p
  apply tendsto_pi_nhds.mpr
  intro r
  by_cases h : p.2.1=r.2.1
  · have hval (d : ℝ) : J (expGenerator (reversibleJumpGenerator q G d) t) p r =
        J (expGenerator (reversibleJumpGenerator q G 0) t) p r := by
      rcases p with ⟨u,⟨i,a⟩⟩
      rcases r with ⟨v,⟨j,b⟩⟩
      change i=j at h
      subst j
      exact congrArg (fun Y : Matrix A A ℂ => Y a b)
        (reversible_diagonal_independent q G d 0 t (Matrix.stdBasisMatrix u v 1) i)
    simpa only [hval,fullyDephasedChoi,if_pos h] using
      (tendsto_const_nhds : Tendsto (fun _ : ℝ => J (expGenerator (reversibleJumpGenerator q G 0) t) p r)
        atTop (𝓝 (J (expGenerator (reversibleJumpGenerator q G 0) t) p r)))
  · let c := (sourceExitRate q p.2.1+sourceExitRate q r.2.1)/2
    have harg : Tendsto (fun d : ℝ => t*(-d-c)) atTop atBot := by
      have hb : Tendsto (fun d : ℝ => -d + -c) atTop atBot :=
        tendsto_atBot_add_const_right _ _ tendsto_neg_atTop_atBot
      simpa [sub_eq_add_neg] using Tendsto.const_mul_atBot tt hb
    have fe := (Complex.continuous_ofReal.tendsto 0).comp (Real.tendsto_exp_atBot.comp harg)
    have he := fe.mul (tendsto_const_nhds : Tendsto
      (fun _ : ℝ => Matrix.stdBasisMatrix p.1 r.1 (1:ℂ) p.2 r.2) atTop
      (𝓝 (Matrix.stdBasisMatrix p.1 r.1 (1:ℂ) p.2 r.2)))
    simpa [Function.comp_def,fullyDephasedChoi,h,PPTChoi.choi,reversible_exponent_offsite,c] using he

#print axioms reversible_dephase_choi_limit
end
end LeanSuite.PPTSlot
