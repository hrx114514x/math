import Suite.PPTV23ReversibleDephaseLimit

namespace LeanSuite.PPTSlot
open Filter
open scoped Matrix BigOperators Topology ComplexOrder
noncomputable section
variable {I A : Type} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]
local notation "V" => (Σ _ : I,A)
local notation "K" => (V×V)
local notation "C" => Matrix K K ℂ
local notation "J" => PPTChoi.choi
local notation "Local" => Matrix A A ℂ→ₗ[ℂ]Matrix A A ℂ

theorem reversible_finite_dephase_strict_transpose [Nonempty I] [Nonempty A]
    (q : I→I→ℝ) (G : I→I→Local) (t : ℝ)
    (q0 : ∀ i j,0≤q i j) (qs : ∀ i j,q i j=q j i) (gu : ∀ i j,G i j 1=1)
    (gs : ∀ i j,hsAdjointChoi (J (G i j))=J (G j i)) (gp : ∀ i j,(J (G i j)).PosSemidef)
    (tt : 0<t) (p : (ptWord (fullyDephasedChoi q G t)).PosDef) :
    ∀ᶠ d : ℝ in atTop, (ptWord (J (expGenerator (reversibleJumpGenerator q G d) t))).PosDef := by
  letI : Nonempty K := ⟨(⟨Classical.choice ‹Nonempty I›,Classical.choice ‹Nonempty A›⟩,⟨Classical.choice ‹Nonempty I›,Classical.choice ‹Nonempty A›⟩)⟩
  let X : C := ptWord (fullyDephasedChoi q G t)
  let Y (d : ℝ) : C := ptWord (J (expGenerator (reversibleJumpGenerator q G d) t))
  have tY : Tendsto Y atTop (𝓝 X) := by
    have F := reversible_dephase_choi_limit q G t tt
    apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_pi_nhds.mpr
    intro j
    exact tendsto_pi_nhds.mp (tendsto_pi_nhds.mp F (i.1,j.2)) (j.1,i.2)
  obtain ⟨c,cp,cb⟩ := posDef_real_hermitian_stable X p
  have e : Tendsto (fun d => entryMass (Y d-X)) atTop (𝓝 0) := by
    have T (i j : K) : Tendsto (fun d => ‖Y d i j-X i j‖) atTop (𝓝 0) := by
      have zj := tendsto_pi_nhds.mp (tendsto_pi_nhds.mp tY i) j
      simpa using (zj.sub (tendsto_const_nhds (x:=X i j))).norm
    have hh := tendsto_finset_sum Finset.univ
      (fun i (_ : i ∈ (Finset.univ : Finset K)) => tendsto_finset_sum Finset.univ
        (fun j (_ : j ∈ (Finset.univ : Finset K)) => T i j))
    simpa only [entryMass,Matrix.sub_apply,Finset.sum_const_zero] using hh
  filter_upwards [e.eventually_lt_const cp,eventually_ge_atTop ((∑ i,(sourceExitRate q i)^2)/2)] with d hd hlarge
  apply cb (Y d) _ hd
  exact wordHerm_preserved _ (reversible_generator_induces_CPTP q G d t q0 qs gu gs gp tt.le hlarge).2.2.isHermitian

#print axioms reversible_finite_dephase_strict_transpose
end
end LeanSuite.PPTSlot
