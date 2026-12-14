import Suite.FranklV22YZS7MixedThreePoint
import Suite.FranklV22YZS7AggregateFullEntropy
import Suite.FranklV22YZS7MixSupport
import Suite.FranklV22YZS12GateUpper
namespace FranklV22YZS7MixedThreePoint
open Real Set Finset FranklV22YZS7Aggregate FranklV22YZS7MixSupport FranklV22YZS7Net
open FranklV22YZS7Projection FranklV22YZS7Ledger FranklV22YZS7Ray80
open FranklV22YZS12GateUpper FranklV22YZS12GateOptimizer FranklV22YZBreakpoints FranklV22YZActualSecondPlane
open FranklV22ShiftEntropyConcave FranklV22YZAdaptiveSecondTier

def θ : ℚ := tile.weights.head!.2
def zP : ℚ := officialParams[8]!
def dS : ℚ := sqrtU (1-tile.left)
private theorem rowData :
    0≤L ∧ cL≤0 ∧ cL≤cH ∧ L*(295/1000)+cL*(61135/100000-1/5)+cH*(1/5)<0 ∧
    0≤θ ∧ θ≤1 ∧ 0≤zP ∧ zP≤1 ∧ 0≤dS ∧ 1-tile.left≤dS^2 ∧
    A=θ+(1-θ)*rdir1 zP/dS ∧ B=θ+(1-θ)*rdir2 zP := by
  native_decide

theorem actual_mixed_three_nine_weighted {I C : Type*} [Fintype I] [Fintype C] [DecidableEq C]
    (w x : I→ℝ) (tr : I→C) (hw : ∀ i,0≤w i) (hW : ∑ i,w i=1)
    (hx : ∀ i,x i∈Icc (0:ℝ) 1) (hm : 0.61135≤WAvg w x)
    (hEntropy : WAvg w (fun i=>h (x i))≤0.295)
    (hMass : aAbove w x 0.993 ∈ Icc (tile.left:ℝ) (1/5)) :
    (∑ i,w i*score (x i))≤sqrt (om:ℝ)*sqrt (actualWeightedOptimizer w x tr) := by
  classical
  let U := gBelow w x 0.993
  let V := gAbove w x 0.993
  let a := aAbove w x 0.993
  let P := actualWeightedOptimizer w x tr
  let O := sqrt (om:ℝ)
  have O0 : 0<O := sqrt_pos.2 (by norm_num [om])
  obtain ⟨lZ,cL0,cLH,budget,θ0,θ1,z0,z1,d0,d2,aE,bE⟩ := rowData
  have b : (L:ℝ)*WAvg w (fun i=>h (x i))+(cL:ℝ)*(WAvg w x-a)+(cH:ℝ)*a≤0 := by
    have E₁ := mul_le_mul_of_nonpos_left hm (Rat.cast_nonpos.mpr cL0)
    have D : a≤(1/5:ℝ) := hMass.2
    have E₂ := mul_le_mul_of_nonneg_right D
      (sub_nonneg.2 (Rat.cast_le.mpr cLH) : 0≤(cH:ℝ)-(cL:ℝ))
    have E₃ := (Rat.cast_lt (K:=ℝ)).mpr budget
    push_cast at E₃
    have E₄ := mul_le_mul_of_nonneg_left hEntropy (Rat.cast_nonneg.mpr lZ)
    norm_num at E₁ E₂ E₃ E₄ ⊢
    nlinarith only [E₁,E₂,E₃,E₄]
  have S := padded_plane_full_entropy_implies_support w x (fun i=>h (x i)) (fun i=>g (x i))
    (fun i=>score (x i)/O) (fun i=>0.993≤x i)
    (WAvg w x) a (WAvg w (fun i=>h (x i))) (L:ℝ) (cL:ℝ) (cH:ℝ) (A:ℝ) (B:ℝ)
    hw rfl rfl le_rfl (Rat.cast_nonneg.mpr lZ) (fun i H=>by
      exact (div_le_iff₀ O0).2 (by
        simpa only [mul_comm] using actual_mixed_three_nine_low (x i) ⟨(hx i).1,(le_of_not_ge H)⟩))
    (fun i H=>by
      exact (div_le_iff₀ O0).2 (by
        simpa only [mul_comm] using actual_mixed_three_nine_high (x i) ⟨H,(hx i).2⟩)) b
  change _≤(A:ℝ)*U+(B:ℝ)*V at S
  have UN : 0≤U := sum_nonneg (fun i _=>by
    apply mul_nonneg (hw i)
    by_cases G : 0.993≤x i <;> simp [G,g])
  have VN : 0≤V := sum_nonneg (fun i _=>by
    apply mul_nonneg (hw i)
    by_cases G : 0.993≤x i <;> simp [G,g])
  have hp : V^2+U^2/(1-a)≤P := original_weighted_gate w x tr hw hW hx 0.993
  have ho : (U+V)^2≤P := by
    have G := original_weighted_gate w x tr hw hW hx 0
    simp only [gAbove,gBelow,aAbove,WAvg,fun i=>(hx i).1,if_true,mul_zero,sum_const_zero,
      zero_pow (by decide : (2:ℕ)≠0),zero_div,add_zero] at G
    have E : U+V=∑ i,w i*g (x i) := by
      unfold U V gBelow gAbove WAvg
      rw [←sum_add_distrib]
      apply sum_congr rfl
      intro i _
      by_cases G : 0.993≤x i <;> simp [G]
    rwa [E]
  have T : sqrt (1-a)≤(dS:ℝ) := by
    have E := (Rat.cast_le (K:=ℝ)).mpr d2
    push_cast at E
    exact sqrt_le_iff.mpr ⟨Rat.cast_nonneg.mpr d0,(sub_le_sub_left hMass.1 1).trans E⟩
  have DH : (d₁ (zP:ℝ))/(dS:ℝ)*U+d₂ (zP:ℝ)*V≤sqrt P :=
    (exact_perspective_support U V a (dS:ℝ) (zP:ℝ) UN VN (hMass.2.trans_lt (by norm_num)) T
      ⟨Rat.cast_nonneg.mpr z0, by exact_mod_cast z1⟩).trans (sqrt_le_sqrt hp)
  have LO : U+V≤sqrt P := le_sqrt_of_sq_le ho
  have AM : (A:ℝ)=(θ:ℝ)+(1-(θ:ℝ))*d₁ (zP:ℝ)/(dS:ℝ) := by
    unfold d₁
    unfold rdir1 at aE
    have E := congrArg (fun q : ℚ=>(q:ℝ)) aE
    push_cast at E
    exact E
  have BM : (B:ℝ)=(θ:ℝ)+(1-(θ:ℝ))*d₂ (zP:ℝ) := by
    unfold d₂
    unfold rdir2 at bE
    have E := congrArg (fun q : ℚ=>(q:ℝ)) bE
    push_cast at E
    exact E
  have Q : (A:ℝ)*U+(B:ℝ)*V≤sqrt P := by
    calc
      _ = (θ:ℝ)*(U+V)+(1-(θ:ℝ))*(d₁ (zP:ℝ)/(dS:ℝ)*U+d₂ (zP:ℝ)*V) := by rw [AM,BM]; ring
      _ ≤ (θ:ℝ)*sqrt P+(1-(θ:ℝ))*sqrt P := add_le_add
        (mul_le_mul_of_nonneg_left LO (Rat.cast_nonneg.mpr θ0))
        (mul_le_mul_of_nonneg_left DH (sub_nonneg.2 (by exact_mod_cast θ1 : (θ:ℝ)≤1)))
      _ = _ := by ring
  have F := S.trans Q
  simp_rw [←mul_div_assoc,←sum_div] at F
  exact by simpa [mul_comm] using (div_le_iff₀ O0).1 F
#print axioms actual_mixed_three_nine_weighted
end FranklV22YZS7MixedThreePoint
