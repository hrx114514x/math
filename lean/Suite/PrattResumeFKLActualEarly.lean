import Suite.PrattResumeFKLWindowMass
import Suite.PrattResumeTinySecondMain

namespace Pratt
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 1500000

/-- Exact interface for the cited external Ford–Konyagin–Luca bound,
    counting all valid increasing prime-chain words with a fixed start.
    This is an explicit assumption, not an axiom declaration or a
    claimed independent Lean proof of the published theorem. -/
def PrattFKLCount (η C : ℝ) : Prop :=
  ∀ q : ℕ, q.Prime → 2 < q → ∀ R : ℝ,20<R → ∀ S : Finset (List ℕ),
    (∀ w∈S,(∀ m∈w,2≤m) ∧
      (∀ n ≤ w.length,(readPrimePath q (w.take n)).Prime) ∧
      (readPrimePath q w:ℝ)/(q:ℝ)≤R) →
    (S.card:ℝ)≤C*R^(1+η)

theorem pratt_fkl_small_radius_extension (η C : ℝ) (hη : 0≤η) (hC : 0≤C)
    (H : PrattFKLCount η C) (q : ℕ) (hq : q.Prime) (hq' : 2 < q)
    (R : ℝ) (hR : 2≤R) (S : Finset (List ℕ))
    (hW : ∀ w∈S,(∀ m∈w,2≤m) ∧
      (∀ n ≤ w.length,(readPrimePath q (w.take n)).Prime) ∧
      (readPrimePath q w:ℝ)/(q:ℝ)≤R) :
    (S.card:ℝ)≤(C*21^(1+η))*R^(1+η) := by
  have hC' : C≤C*21^(1+η) := by
    have Hn : 1≤(21:ℝ)^(1+η) := Real.one_le_rpow (by norm_num) (by linarith)
    simpa only [mul_one] using mul_le_mul_of_nonneg_left Hn hC
  by_cases h : 20<R
  · exact (H q hq hq' R h S hW).trans (mul_le_mul_of_nonneg_right hC' (by positivity))
  · have Hint := H q hq hq' 21 (by norm_num) S
      (fun w hw=>⟨(hW w hw).1,(hW w hw).2.1,(hW w hw).2.2.trans (by linarith)⟩)
    have Hn : 1≤R^(1+η) := Real.one_le_rpow (by linarith) (by linarith)
    have HX := mul_le_mul_of_nonneg_left Hn (show 0≤C*21^(1+η) by positivity)
    exact Hint.trans (by simpa only [mul_one] using HX)

/-- Actual FKL-derived early-prefix mass O(u^(1/16)), with a named
    coefficient, on the source's ratio window u^(b+5). -/
theorem pratt_fkl_early_prefix_weight (η C b : ℝ) (hη : 0<η) (hη' : η≤1)
    (hb : 0≤b) (hC : 0≤C) (hSmall : 2*η*(b+5)≤1/16)
    (H : PrattFKLCount η C) :
    ∃ C' : ℝ, 0≤C' ∧ ∀ q : ℕ, q.Prime → 2 < q → 1≤Real.log (q:ℝ) →
      ∀ S : Finset (List ℕ),
      (∀ w∈S,(∀ m∈w,2≤m) ∧
        (∀ n ≤ w.length,(readPrimePath q (w.take n)).Prime) ∧
        (readPrimePath q w:ℝ)/(q:ℝ)≤(Real.log (q:ℝ))^(b+5)) →
      ∑ w∈S,prattTinyWeight ((2:ℝ)^η) q w≤C'*(Real.log (q:ℝ))^(1/16:ℝ) := by
  classical
  let C₀ := C*21^(1+η)
  let C₁ := C₀*(2:ℝ)^(1+η)/((2:ℝ)^(2*η)-1)
  have hC₀ : 0≤C₀ := by unfold C₀; positivity
  have hC₁ : 0≤C₁ := by
    unfold C₁
    exact div_nonneg (by positivity) (sub_nonneg.mpr (Real.one_le_rpow (by norm_num) (by positivity)))
  refine ⟨C₁*(2:ℝ)^(2*η),by positivity,fun q hq hq' hu S hs=>?_⟩
  let u := Real.log (q:ℝ)
  have hup : 0 < u := by linarith
  let R := u^(b+5)
  let ratio (w : List ℕ) := (readPrimePath q w:ℝ)/(q:ℝ)
  have hR : 1≤R := Real.one_le_rpow hu (by linarith)
  have hD (w : List ℕ) (hw : w∈S) : (2:ℝ)^w.length≤ratio w := by
    unfold ratio
    apply (le_div_iff₀ (by exact_mod_cast hq.pos)).mpr
    exact_mod_cast primePath_doubling w q (hs w hw).1
  have hCount (r : ℝ) (hr : 2≤r) :
      ((S.filter fun w=>ratio w≤r).card:ℝ)≤C₀*r^(1+η) := by
    apply pratt_fkl_small_radius_extension η C hη.le hC H q hq hq' r hr
    intro w hw
    exact ⟨(hs w (Finset.mem_filter.mp hw).1).1,
      (hs w (Finset.mem_filter.mp hw).1).2.1,(Finset.mem_filter.mp hw).2⟩
  have EQ (w : List ℕ) (hw : w∈S) :
      prattTinyWeight ((2:ℝ)^η) q w=((2:ℝ)^η)^w.length/ratio w := by
    unfold prattTinyWeight ratio
    have Hq : (q:ℝ)≠0 := by exact_mod_cast hq.ne_zero
    have Hp : (readPrimePath q w:ℝ)≠0 := by
      have H := (hs w hw).2.1 w.length le_rfl
      rw [List.take_length] at H
      exact_mod_cast H.ne_zero
    field_simp [Hq,Hp]
  rw [Finset.sum_congr rfl EQ]
  have HF := pratt_fkl_ratio_window_mass S ratio List.length η C₀ R hη hη' hC₀ hR hD
    (fun w hw=>(hs w hw).2.2) hCount
  calc
    _ ≤ C₁*(2*R)^(2*η) := HF
    _ = C₁*(2:ℝ)^(2*η)*u^((b+5)*(2*η)) := by
      unfold R
      rw [Real.mul_rpow (by norm_num) (by positivity),←Real.rpow_mul hup.le]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hu
      (by nlinarith only [hSmall])) (by positivity)

#print axioms pratt_fkl_early_prefix_weight
end
end Pratt
