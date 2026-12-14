import Suite.FranklS31DiagonalPairs
import Suite.FranklS31TightRowOneSourceIdentity
import Suite.FranklV22YZEarlyRawTransfer

namespace FranklS31FittedBandBranch
open Set Real
open FranklS31Directed FranklS31DiagonalPairs FranklS31SevenSingleton
open FranklS31AllOriginalRankDebits
open FranklS31TightRowOne (ent sub_real neg_real mul_real zero_real one_real rat_real k0 m)

theorem bin_entropy_AST (a : FranklS31TightRowOne.E) (ρ : Nat→ℝ) :
    (FranklS31TightRowOne.ent a).real ρ=binEntropy (a.real ρ) := by
  unfold ent
  rw [binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  unfold negMulLog
  simp only [sub_real,neg_real,mul_real,zero_real,one_real,Expr.real]
  ring

noncomputable def gap (j : Fin 7) (v : ℝ) :=
  let k := FranklS31TightRowOne.k0.real (fun _=>0)-((originalSeven j).κ:ℝ)
  binEntropy (v^2)-k*v^2-((0.6112:ℝ)*((stripe j).tau:ℝ))^2

theorem branch_eq_gap (j : Fin 7) (ρ : Nat→ℝ) (i : Nat) :
    (branchGap j (.coord i)).real ρ=gap j (ρ i) := by
  unfold branchGap gap
  simp only [FranklS31TightRowOne.sq,sub_real,mul_real,bin_entropy_AST,rat_real,Expr.real,m,pow_two]
  change binEntropy (ρ i*ρ i)-(k0.real (fun _=>0)-((originalSeven j).κ:ℝ))*(ρ i*ρ i)-
    (((0.6112:ℚ):ℝ)*((stripe j).tau:ℝ))*(((0.6112:ℚ):ℝ)*((stripe j).tau:ℝ)) = _
  norm_num

/-- No finite cover is needed for the actual branch within this band:
concavity in the squared rate and strict endpoint gaps suffice. -/
theorem free_branch_between {j : Fin 7}
    (hl : 0<gap j 0.85248) (hh : 0<gap j 0.8556)
    {u : ℝ} (hu : u∈Set.Icc (0.85248:ℝ) 0.8556) : 0<gap j u := by
  let k := FranklS31TightRowOne.k0.real (fun _=>0)-((originalSeven j).κ:ℝ)
  let c := ((0.6112:ℝ)*((stripe j).tau:ℝ))^2
  let F := fun v : ℝ=>binEntropy v-k*v-c
  let a : ℝ := (0.85248:ℝ)^2
  let b : ℝ := (0.8556:ℝ)^2
  let t : ℝ := (u^2-a)/(b-a)
  have dab : 0<b-a := by norm_num [a,b]
  have hu0 : 0≤u := (by norm_num : (0:ℝ)≤0.85248).trans hu.1
  have H₁ : a≤u^2 := pow_le_pow_left₀ (by norm_num) hu.1 2
  have H₂ : u^2≤b := pow_le_pow_left₀ hu0 hu.2 2
  have ht : 0≤t := div_nonneg (sub_nonneg.mpr H₁) dab.le
  have ht1 : t≤1 := (div_le_iff₀ dab).mpr (by linarith only [H₂])
  have huEq : (1-t)*a+t*b=u^2 := by
    dsimp [t]
    field_simp [dab.ne']
    ring
  have hC := (strictConcave_binEntropy.concaveOn.2
    (show a∈Set.Icc (0:ℝ) 1 by norm_num [a,Set.mem_Icc])
    (show b∈Set.Icc (0:ℝ) 1 by norm_num [b,Set.mem_Icc])
    (sub_nonneg.mpr ht1) ht (show 1-t+t=1 by ring))
  change (1-t)*binEntropy a+t*binEntropy b≤binEntropy ((1-t)*a+t*b) at hC
  rw [huEq] at hC
  change 0<F a at hl
  change 0<F b at hh
  change 0<F (u^2)
  have W : 0<(1-t)*F a+t*F b := by
    by_cases h : t=0
    · simpa [h] using hl
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht1) hl.le) (mul_pos (lt_of_le_of_ne ht (Ne.symm h)) hh)
  have WC : (1-t)*F a+t*F b≤F (u^2) := by
    unfold F
    have E := congrArg (fun z=>k*z) huEq
    have H : (1-t)*(binEntropy a-k*a-c)+t*(binEntropy b-k*b-c) =
      (1-t)*binEntropy a+t*binEntropy b-k*((1-t)*a+t*b)-c := by ring
    rw [H,huEq]
    exact sub_le_sub_right (sub_le_sub_right hC _) _
  exact W.trans_le WC

theorem true_band_j_uses_free_branch (j : Fin 7) {u : ℝ}
    (hu : u∈Set.Icc (0.85248:ℝ) 0.8556) : 0<gap j u := by
  have H (right : Bool) : 0<gap j (qRat right) := by
    have I : (qRat right:ℝ)∈Set.Icc ((qRat right:ℝ)-0.00001) ((qRat right:ℝ)+0.00001) := by
      constructor <;> linarith
    have S := (verified_diag_conditional j right (fourteen_boxes_checked j right) I I
      (show (0:ℝ)∈Set.Icc 0 1 by norm_num [Set.mem_Icc])).2.1
    rw [branch_eq_gap] at S
    exact S
  have L := H false
  have U := H true
  norm_num [qRat] at L U
  apply free_branch_between (j:=j) _ _ hu
  · norm_num
    exact L
  · norm_num
    exact U

end FranklS31FittedBandBranch
#print axioms FranklS31FittedBandBranch.free_branch_between
#print axioms FranklS31FittedBandBranch.true_band_j_uses_free_branch
