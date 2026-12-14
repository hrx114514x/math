import Suite.PPTV23NonsepEntryOpen
namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators ComplexOrder
noncomputable section
variable {A : Type} [Fintype A] [DecidableEq A]
local notation "C" => Matrix (A×A) (A×A) ℂ

theorem strong_reset_diluted_entangled_corner (X : C) (hx : ¬productSeparable X)
    (γ t : ℝ) (g0 : 0≤γ) (t0 : 0≤t) :
    ∃ L : ℕ, ∀ l : ℕ, L≤l →
      ¬productSeparable (((Real.exp (-γ*t):ℝ):ℂ)•X+
        (((1-Real.exp (-γ*t))/(Fintype.card A+l):ℝ):ℂ)•(1:C)) := by
  let a := Real.exp (-γ*t)
  have a0 : 0<a := Real.exp_pos _
  have a1 : a≤1 := Real.exp_le_one_iff.mpr (by nlinarith [mul_nonneg g0 t0])
  obtain ⟨ε,ep,ne⟩ := nonseparability_stable_entries X hx
  obtain ⟨L,hL⟩ := exists_nat_gt (max 1 (1/(ε*a)))
  refine ⟨L,?_⟩
  intro l hl e
  let b : ℝ := (1-a)/(Fintype.card A+l)
  have lmax : max 1 (1/(ε*a))<(l:ℝ) := hL.trans_le (by exact_mod_cast hl)
  have lp : 0<(l:ℝ) := by linarith [(le_max_left (1:ℝ) (1/(ε*a))).trans_lt lmax]
  have cl : (l:ℝ)≤(Fintype.card A:ℝ)+l := le_add_of_nonneg_left (Nat.cast_nonneg _)
  have b0 : 0≤b := div_nonneg (sub_nonneg.mpr a1) (lp.le.trans cl)
  have eq : ((a⁻¹:ℝ):ℂ)•((a:ℂ)•X+(b:ℂ)•(1:C))=X+((a⁻¹*b:ℝ):ℂ)•1 := by
    change (a⁻¹:ℝ) • ((a:ℝ)•X+(b:ℝ)•(1:C))=_
    rw [smul_add,smul_smul,smul_smul,inv_mul_cancel₀ a0.ne',one_smul]
    rfl
  have e' := productSeparable_nonneg_smul _ e _ (inv_nonneg.mpr a0.le)
  change productSeparable (((a⁻¹:ℝ):ℂ)•((a:ℂ)•X+(b:ℂ)•(1:C))) at e'
  rw [eq] at e'
  apply ne _ _ e'
  intro i j
  have b1 : b≤1/l := by
    apply (div_le_div_iff₀ (lp.trans_le cl) lp).mpr
    nlinarith [mul_nonneg a0.le lp.le,show 0≤(Fintype.card A:ℝ) by positivity]
  have bl : 1/(l:ℝ)<ε*a := by
    apply (div_lt_iff₀ lp).mpr
    have q := (div_lt_iff₀ (mul_pos ep a0)).mp ((le_max_right (1:ℝ) (1/(ε*a))).trans_lt lmax)
    simpa [mul_comm] using q
  have bb : a⁻¹*b<ε := by
    rw [←div_eq_inv_mul]
    exact (div_lt_iff₀ a0).mpr (b1.trans_lt bl)
  simp only [Matrix.add_apply,Matrix.smul_apply,add_sub_cancel_left,smul_eq_mul,norm_mul,Complex.norm_real]
  rw [Real.norm_of_nonneg (inv_nonneg.mpr a0.le),Real.norm_of_nonneg b0]
  by_cases ij : i=j
  · simpa [Matrix.one_apply,ij] using bb
  · simpa [Matrix.one_apply,ij] using ep

#print axioms strong_reset_diluted_entangled_corner
end
end LeanSuite.PPTSlot
