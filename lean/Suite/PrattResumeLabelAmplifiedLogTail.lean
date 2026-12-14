import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic

namespace Pratt
open scoped BigOperators
noncomputable section

/-- Discrete log-harmonic tail behind the boundary diagonal contraction.
The argument uses no asymptotic notation or convergence hypothesis. -/
theorem pratt_label_amplified_log_tail (W : ℝ) (hW : 0<W) (N M : ℕ) (hN : W≤N) :
    (∑ n∈Finset.Ico N M, 1/(((n:ℝ)+1)*(1+Real.log (((n:ℝ)+1)/W))^2))
      ≤ 1/(1+Real.log ((N:ℝ)/W)) := by
  let F (n : ℕ) := 1/(1+Real.log ((n:ℝ)/W))
  have hF (n : ℕ) (hn : N≤n) : 0≤F n := by
    have HH : W≤(n:ℝ) := hN.trans (by exact_mod_cast hn)
    have HL := Real.log_nonneg ((le_div_iff₀ hW).mpr (by simpa using HH))
    exact one_div_nonneg.mpr (by linarith)
  by_cases hNM : N≤M
  · have hStep (n : ℕ) (hn : n∈Finset.Ico N M) :
       1/(((n:ℝ)+1)*(1+Real.log (((n:ℝ)+1)/W))^2) ≤ F n-F (n+1) := by
      have hnr : W≤(n:ℝ) := hN.trans (by exact_mod_cast (Finset.mem_Ico.mp hn).1)
      have hn₀ : 0<(n:ℝ) := hW.trans_le hnr
      let a := 1+Real.log ((n:ℝ)/W)
      let b := 1+Real.log (((n:ℝ)+1)/W)
      have ha : 0<a := by
        have H := Real.log_nonneg ((le_div_iff₀ hW).mpr (by simpa using hnr))
        unfold a
        linarith
      have hab : a≤b := add_le_add_left
        (Real.log_le_log (div_pos hn₀ hW) (div_le_div_of_nonneg_right (by linarith) hW.le)) 1
      have hb := ha.trans_le hab
      have hLog := Real.log_le_sub_one_of_pos (div_pos hn₀ (show 0<(n:ℝ)+1 by positivity))
      rw [Real.log_div hn₀.ne' (show (n:ℝ)+1≠0 by positivity)] at hLog
      have hLog' : 1/((n:ℝ)+1)≤b-a := by
        unfold a b
        rw [Real.log_div hn₀.ne' hW.ne',Real.log_div (by positivity : (n:ℝ)+1≠0) hW.ne']
        have H : (n:ℝ)/((n:ℝ)+1)-1= -(1/((n:ℝ)+1)) := by
          field_simp
          <;> ring
        rw [H] at hLog
        linarith
      have hDen : a*b≤b^2 := by
        nlinarith [mul_le_mul_of_nonneg_right hab hb.le]
      change _ ≤ F n-F (n+1)
      have hEq : F n-F (n+1)=(b-a)/(a*b) := by
        unfold F
        push_cast
        change 1/a-1/b=(b-a)/(a*b)
        field_simp [ha.ne',hb.ne']
        <;> ring
      rw [hEq]
      calc
        _ = (1/((n:ℝ)+1))/b^2 := by
          change 1/(((n:ℝ)+1)*b^2)=(1/((n:ℝ)+1))/b^2
          exact (div_div _ _ _).symm
        _ ≤ (b-a)/b^2 := div_le_div_of_nonneg_right hLog' (sq_nonneg _)
        _ ≤ _ := div_le_div_of_nonneg_left (sub_nonneg.mpr hab) (mul_pos ha hb) hDen
    calc
      _ ≤ (∑ n∈Finset.Ico N M,(F n-F (n+1))) := Finset.sum_le_sum hStep
      _ = F N-F M := by
        simpa only [neg_sub_neg] using (Finset.sum_Ico_sub (fun j=>-F j) hNM)
      _ ≤ F N := sub_le_self _ (hF M hNM)
  · rw [Finset.Ico_eq_empty_of_le (le_of_not_ge hNM),Finset.sum_empty]
    exact hF N le_rfl


theorem pratt_label_amplified_scaled_log_tail (L : ℝ) (hL : 0<L) (ν : ℝ) (hν : 0<ν) :
    ∃ B : ℝ,1≤B ∧ ∀ (A : ℝ) (N M : ℕ),0<A → B*A≤(N:ℝ)*L →
      (∑ n∈Finset.Ico N M, 1/(((n:ℝ)+1)*L*
          (1+Real.log (((n:ℝ)+1)*L/A))^2))≤ν := by
  let B := Real.exp (1/(ν*L))
  have hB : 1≤B := Real.one_le_exp (by positivity)
  refine ⟨B,hB,?_⟩
  intro A N M hA hCut
  let W := A/L
  have hW : 0<W := div_pos hA hL
  have hN : W≤N := (div_le_iff₀ hL).mpr ((le_mul_of_one_le_left hA.le hB).trans hCut)
  have H := div_le_div_of_nonneg_right (pratt_label_amplified_log_tail W hW N M hN) hL.le
  have hEx (t : ℝ) : t/W=t*L/A := by unfold W; field_simp
  have hEq :
      (∑ n∈Finset.Ico N M, 1/(((n:ℝ)+1)*L*(1+Real.log (((n:ℝ)+1)*L/A))^2))=
        (∑ n∈Finset.Ico N M, 1/(((n:ℝ)+1)*(1+Real.log (((n:ℝ)+1)/W))^2))/L := by
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro n hn
    rw [hEx]
    rw [div_div]
    ring
  rw [hEq]
  apply H.trans
  have h₀ : B≤(N:ℝ)/W := by
    rw [hEx]
    exact (le_div_iff₀ hA).mpr hCut
  have hLog := Real.log_le_log (zero_lt_one.trans_le hB) h₀
  change Real.log (Real.exp (1/(ν*L)))≤Real.log ((N:ℝ)/W) at hLog
  rw [Real.log_exp] at hLog
  have hPos : 0<1+Real.log ((N:ℝ)/W) := by linarith [show 0 < 1/(ν*L) by positivity]
  apply (div_le_iff₀ hL).mpr
  apply (div_le_iff₀ hPos).mpr
  have HL := (div_le_iff₀ (mul_pos hν hL)).mp hLog
  nlinarith [mul_nonneg hν.le hL.le]

#print axioms pratt_label_amplified_scaled_log_tail


/-- Complete numerical smallness of the boundary-diagonal displayed sum
once the genuine dyads lie in a log interval of O(sqrt U) shells. -/
theorem pratt_label_amplified_boundary_numeric (L C ν : ℝ) (hL : 0<L) (hC : 0≤C) (hν : 0<ν) :
    ∃ B U₀ : ℝ,1≤B ∧ 1≤U₀ ∧ ∀ (U : ℝ) (N M : ℕ),
      U₀≤U → 0<Real.log U → B*Real.log U≤(N:ℝ)*L →
      ((M-N : ℕ):ℝ)≤C*Real.sqrt U →
      (∑ n∈Finset.Ico N M,
        ((1+10*Real.log U/(((n:ℝ)+1)*L))/U
          +1/(((n:ℝ)+1)*L*(1+Real.log (((n:ℝ)+1)*L/Real.log U))^2))) ≤ ν := by
  obtain ⟨B,hB,HB⟩:=pratt_label_amplified_scaled_log_tail L hL (ν/2) (by positivity)
  let D := 22*C/ν
  let U₀ := max 1 (D^2)
  have hD : 0≤D := by unfold D; positivity
  refine ⟨B,U₀,hB,le_max_left _ _,?_⟩
  intro U N M hU hLog hCut hCard
  have hU₁ : 1≤U := (le_max_left (1:ℝ) (D^2)).trans hU
  have hUpos : 0<U := by linarith
  have hU₂ : D^2≤U := (le_max_right (1:ℝ) (D^2)).trans hU
  have hS : D≤Real.sqrt U := (Real.le_sqrt hD hUpos.le).mpr hU₂
  have hS₀ : 0<Real.sqrt U := Real.sqrt_pos.mpr hUpos
  have hTerm (n : ℕ) (hn : n∈Finset.Ico N M) :
      (1+10*Real.log U/(((n:ℝ)+1)*L))/U ≤ 11/U := by
    have hNn : (N:ℝ)≤(n:ℝ)+1 := by
      have H := Nat.cast_le (α:=ℝ).mpr (Finset.mem_Ico.mp hn).1
      linarith
    have hV : Real.log U≤((n:ℝ)+1)*L :=
      ((le_mul_of_one_le_left hLog.le hB).trans hCut).trans
        (mul_le_mul_of_nonneg_right hNn hL.le)
    have H : 10*Real.log U/(((n:ℝ)+1)*L)≤10 :=
      (div_le_iff₀ (hLog.trans_le hV)).mpr (by linarith)
    exact div_le_div_of_nonneg_right (by linarith) hUpos.le
  have hFirst :
      (∑ n∈Finset.Ico N M, (1+10*Real.log U/(((n:ℝ)+1)*L))/U)≤ν/2 := by
    have HH := Finset.sum_le_sum hTerm
    rw [Finset.sum_const,nsmul_eq_mul,Nat.card_Ico] at HH
    apply HH.trans
    calc
      _ ≤ (C*Real.sqrt U)*(11/U) :=
        mul_le_mul_of_nonneg_right hCard (by positivity)
      _ = 11*C/Real.sqrt U := by
        field_simp [hUpos.ne',hS₀.ne']
        nlinarith [Real.sq_sqrt hUpos.le]
      _ ≤ ν/2 := (div_le_iff₀ hS₀).mpr (by
        change 22*C/ν ≤ Real.sqrt U at hS
        have H := (div_le_iff₀ hν).mp hS
        nlinarith)
  rw [Finset.sum_add_distrib]
  exact (add_le_add hFirst (HB (Real.log U) N M hLog hCut)).trans_eq (by ring)

#print axioms pratt_label_amplified_boundary_numeric

#print axioms pratt_label_amplified_log_tail
end
end Pratt
