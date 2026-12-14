import Suite.PrattResumeLabelRootModelTail
import Suite.PrattResumeLabelFixedShiftedPrimeDyad
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

namespace Pratt
open Filter
open scoped BigOperators Classical Topology
noncomputable section
set_option maxHeartbeats 3200000

/-- A positive reciprocal-log mass lower bound in the actual residue
class 1 modulo q, using H via the verified fixed modulus dyadic law.
Only a lower bound is needed to deduce strict balancing masses. -/
theorem pratt_label_fixed_progression_root_lower (H : PrattLabelsExternalH) (q : ℕ) (hq : q.Prime) :
    ∃ c : ℝ,0<c ∧ ∀ᶠ J : ℕ in atTop,
      ∃ S : Finset ℕ,(∀ r∈S,r.Prime ∧ q∣r-1 ∧ Real.exp ((J:ℝ)*Real.log 2)<(r:ℝ)) ∧
        c/(J:ℝ)≤∑ r∈S,prattLabelRootModel r := by
  obtain ⟨K,hK,HK⟩:=pratt_label_fixed_shifted_prime_dyad H q hq (1/4) (by norm_num) (by norm_num)
  let l := Real.log 2
  let Q := (q:ℝ)-1
  have hQ : 0<Q := sub_pos.mpr (by exact_mod_cast hq.one_lt)
  have hl : 0<l := Real.log_pos (by norm_num)
  let c := 1/(16*l^2*Q)
  have hc : 0<c := by unfold c; positivity
  have hPow (j : ℕ) : j≤2^j := by
    induction j with
    | zero => norm_num
    | succ j IH =>
      rw [pow_succ]
      have H : 0<2^j := by positivity
      omega
  have hT : Tendsto (fun j : ℕ=>2^j) atTop atTop := by
    apply tendsto_atTop.mpr
    intro j
    filter_upwards [eventually_ge_atTop j] with n hn
    exact hn.trans (hPow n)
  have hLog : Tendsto (fun j : ℕ=>Real.log ((2^j:ℕ):ℝ)) atTop atTop :=
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).comp hT
  have HL : Tendsto (fun x : ℝ=>K*x^(-(1/4):ℝ)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_rpow_neg_atTop (by norm_num : 0<(1/4:ℝ))).const_mul K
  have HE := hLog.eventually ((tendsto_order.mp HL).2 (1/(2*Q)) (by positivity))
  have HH : ∀ᶠ j : ℕ in atTop,
      ((2^j:ℕ):ℝ)/(2*Real.log ((2^j:ℕ):ℝ)*Q)≤((prattLabelShiftedPrimeDyad q (2^j)).card:ℝ) := by
    filter_upwards [hT.eventually HK,HE,eventually_ge_atTop (1:ℕ)] with j H₁ H₂ hj
    let X := 2^j
    let U := Real.log (X:ℝ)
    have hX : (1:ℝ)<X := by
      unfold X
      exact_mod_cast (show 1<2^j from one_lt_pow₀ (by decide) (by omega))
    have hU : 0<U := Real.log_pos hX
    change K*U^(-(1/4):ℝ)<1/(2*Q) at H₂
    dsimp only at H₁
    change |((prattLabelShiftedPrimeDyad q X).card:ℝ)-((X:ℝ)/U)/Q|≤
      K*(X:ℝ)*U^(-1-(1/4:ℝ)) at H₁
    have HH : K*(X:ℝ)*U^(-1-(1/4:ℝ))≤(X:ℝ)/(2*U*Q) := by
      rw [show (-1-(1/4:ℝ))=(-(1/4:ℝ)-1) by ring,Real.rpow_sub hU,Real.rpow_one]
      calc
        _ = ((X:ℝ)/U)*(K*U^(-(1/4):ℝ)) := by ring
        _ ≤ ((X:ℝ)/U)*(1/(2*Q)) := mul_le_mul_of_nonneg_left H₂.le (by positivity)
        _ = _ := by ring
    have H₃ := (abs_le.mp (H₁.trans HH)).1
    have H₄ : ((X:ℝ)/U)/Q=2*((X:ℝ)/(2*U*Q)) := by ring
    rw [H₄] at H₃
    exact (show (X:ℝ)/(2*U*Q)≤((prattLabelShiftedPrimeDyad q X).card:ℝ) from by linarith)
  obtain ⟨J₀,hJ₀⟩:=eventually_atTop.mp HH
  refine ⟨c,hc,?_⟩
  filter_upwards [eventually_ge_atTop (max J₀ 1)] with J hJ
  let I := Finset.Ico J (2*J)
  let P (j : ℕ) := prattLabelShiftedPrimeDyad q (2^j)
  let S := I.biUnion P
  have hJ₁ : 1≤J := (le_max_right _ _).trans hJ
  have hJR : (0:ℝ)<J := by exact_mod_cast hJ₁
  have hLogX (j : ℕ) : Real.log ((2^j:ℕ):ℝ)=(j:ℝ)*l := by
    rw [Nat.cast_pow,Nat.cast_ofNat,Real.log_pow]
  have hS (r : ℕ) (hr : r∈S) : r.Prime ∧ q∣r-1 ∧ Real.exp ((J:ℝ)*l)<(r:ℝ) := by
    obtain ⟨j,hj,hrJ⟩:=Finset.mem_biUnion.mp hr
    obtain ⟨hrI,hp,hd⟩:=Finset.mem_filter.mp hrJ
    have hJJ := (Finset.mem_Ico.mp hj).1
    have HP : ((2^j:ℕ):ℝ)<r := by
      exact_mod_cast (show 2^j<r from (Finset.mem_Icc.mp hrI).1)
    have Hmul : (J:ℝ)*l≤(j:ℝ)*l :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hJJ) hl.le
    have HR := Real.exp_le_exp.mpr (Hmul.trans_eq (hLogX j).symm)
    rw [Real.exp_log (by positivity)] at HR
    exact ⟨hp,hd,HR.trans_lt HP⟩
  have hD : Set.PairwiseDisjoint (↑I) P := by
    intro i hi j hj hne
    apply Finset.disjoint_left.mpr
    intro r hr₁ hr₂
    have H₁ := Finset.mem_Icc.mp (Finset.mem_filter.mp hr₁).1
    have H₂ := Finset.mem_Icc.mp (Finset.mem_filter.mp hr₂).1
    rcases lt_or_gt_of_ne hne with h | h
    · have H : 2*(2^i)≤(2^j:ℕ) := by
        rw [mul_comm,←pow_succ]
        exact Nat.pow_le_pow_right (by norm_num) h
      omega
    · have H : 2*(2^j)≤(2^i:ℕ) := by
        rw [mul_comm,←pow_succ]
        exact Nat.pow_le_pow_right (by norm_num) h
      omega
  have hRow (j : ℕ) (hj : j∈I) :
      c/(J:ℝ)^2≤∑ r∈P j,prattLabelRootModel r := by
    let X := 2^j
    let U := Real.log (X:ℝ)
    have hj₁ : 1≤j := hJ₁.trans (Finset.mem_Ico.mp hj).1
    have hX : 0<(X:ℝ) := by unfold X; positivity
    have hU : 0<U := by unfold U X; rw [hLogX]; exact mul_pos (by exact_mod_cast hj₁) hl
    have hJj : (j:ℝ)+1≤2*(J:ℝ) := by exact_mod_cast (Finset.mem_Ico.mp hj).2
    have hU₂ : U+l≤2*(J:ℝ)*l := by
      unfold U X
      rw [hLogX]
      nlinarith only [mul_le_mul_of_nonneg_right hJj hl.le]
    have hLocal (r : ℕ) (hr : r∈P j) :
        1/((2*(X:ℝ))*(U+l))≤prattLabelRootModel r := by
      obtain ⟨hrI,hp,_⟩:=Finset.mem_filter.mp hr
      have hp₀ : (0:ℝ)<r := by exact_mod_cast hp.pos
      have hLog := Real.log_le_log hp₀ (show (r:ℝ)≤2*(X:ℝ) from by
        exact_mod_cast (Finset.mem_Icc.mp hrI).2)
      rw [Real.log_mul (by norm_num) hX.ne'] at hLog
      have hLog' : Real.log (r:ℝ)≤U+l := by linarith
      have hPos : 0<Real.log (r:ℝ) := Real.log_pos (by exact_mod_cast hp.one_lt)
      rw [prattLabelRootModel,if_pos hp]
      exact div_le_div_of_nonneg_left (by norm_num) (mul_pos hp₀ hPos)
        (mul_le_mul (by exact_mod_cast (Finset.mem_Icc.mp hrI).2) hLog' hPos.le (by positivity))
    have HCount := hJ₀ j ((le_max_left _ _).trans (hJ.trans (Finset.mem_Ico.mp hj).1))
    change (X:ℝ)/(2*U*Q)≤((P j).card:ℝ) at HCount
    have HNum : 1/(16*l^2*Q*(J:ℝ)^2)≤1/(4*U*(U+l)*Q) := by
      have HH : U*(U+l)≤(2*(J:ℝ)*l)^2 :=
        (mul_le_mul (le_of_lt (lt_add_of_pos_right U hl) |>.trans hU₂) hU₂
          (by positivity) (by positivity)).trans_eq (by ring)
      refine div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_
      calc
        _ = (4*Q)*(U*(U+l)) := by ring
        _ ≤ (4*Q)*(2*(J:ℝ)*l)^2 := mul_le_mul_of_nonneg_left HH (by positivity)
        _ = _ := by ring
    calc
      _ = 1/(16*l^2*Q*(J:ℝ)^2) := by unfold c; rw [div_div]
      _ ≤ 1/(4*U*(U+l)*Q) := HNum
      _ = ((X:ℝ)/(2*U*Q))*(1/((2*(X:ℝ))*(U+l))) := by
        field_simp [hX.ne',hU.ne',hQ.ne',show (U+l)≠0 by positivity] <;> ring
      _ ≤ ((P j).card:ℝ)*(1/((2*(X:ℝ))*(U+l))) :=
        mul_le_mul_of_nonneg_right HCount (by positivity)
      _ = ∑ r∈P j,1/((2*(X:ℝ))*(U+l)) := by simp [mul_comm]
      _ ≤ _ := Finset.sum_le_sum hLocal
  refine ⟨S,hS,?_⟩
  change _≤∑ r∈I.biUnion P,_
  rw [Finset.sum_biUnion hD]
  have H := Finset.sum_le_sum hRow
  have HE : c/(J:ℝ)=∑ _j∈I,c/(J:ℝ)^2 := by
    simp only [Finset.sum_const,nsmul_eq_mul,I,Nat.card_Ico,show 2*J-J=J by omega]
    field_simp [hJR.ne']
    <;> ring
  exact HE.le.trans H

#print axioms pratt_label_fixed_progression_root_lower
end
end Pratt
