import Suite.Glue55Extreme

namespace LeanSuite.Glue55
open scoped Matrix ComplexOrder BigOperators
set_option maxHeartbeats 0
set_option maxRecDepth 6000

def leftLabel (i : A25) : Fin 5 := ⟨i.val / 5, by have := i.isLt; omega⟩
def rightLabel (i : A25) : Fin 5 := ⟨i.val % 5, by omega⟩

theorem entry_left (i j : A25) : leftLabel (entry i j) = leftLabel j := by
  apply Fin.ext
  change (j.val / 5 * 5 + i.val % 5) / 5 = j.val / 5
  omega

theorem entry_right (i j : A25) : rightLabel (entry i j) = rightLabel i := by
  apply Fin.ext
  change (j.val / 5 * 5 + i.val % 5) % 5 = i.val % 5
  omega

noncomputable def prodVec (u v : Fin 5 → ℂ) (i : A25) : ℂ := u (leftLabel i) * v (rightLabel i)
noncomputable def pureMat (z : A25 → ℂ) : Matrix A25 A25 ℂ := fun i j => z i * star (z j)

theorem pure_psd (z : A25 → ℂ) : (pureMat z).PosSemidef := by
  let L : Matrix A25 (Fin 1) ℂ := fun i _ => z i
  have he : L*Lᴴ = pureMat z := by
    ext i j
    simp [Matrix.mul_apply, L, pureMat]
  rw [← he]
  exact Matrix.posSemidef_self_mul_conjTranspose L

theorem prod_ppt (u v : Fin 5 → ℂ) : ptLeft (pureMat (prodVec u v)) =
    pureMat (prodVec (star u) v) := by
  ext i j
  change pureMat (prodVec u v) (entry i j) (entry j i) = _
  simp only [pureMat, prodVec, entry_left, entry_right, Pi.star_apply, star_mul', star_star]
  ring

theorem pure_sum_psd {r : ℕ} (S : Finset (Fin r)) (u v : Fin r → Fin 5 → ℂ) :
    (∑ i ∈ S, pureMat (prodVec (u i) (v i))).PosSemidef := by
  classical
  induction S using Finset.induction with
  | empty => simp [Matrix.PosSemidef.zero]
  | insert a S aS ih => rw [Finset.sum_insert aS]; exact (pure_psd _).add ih

theorem pt_pure_sum {r : ℕ} (S : Finset (Fin r)) (u v : Fin r → Fin 5 → ℂ) :
    ptLeft (∑ i ∈ S, pureMat (prodVec (u i) (v i))) =
      ∑ i ∈ S, pureMat (prodVec (star (u i)) (v i)) := by
  classical
  induction S using Finset.induction with
  | empty => simp only [Finset.sum_empty]; rfl
  | insert a S aS ih => simp only [Finset.sum_insert aS, ptLinear_add, ih, prod_ppt]

/-- Unnormalized separability: positive weights can be absorbed into the
pure product vectors. -/
def GlueSeparable (Y : Matrix A25 A25 ℂ) : Prop :=
  ∃ (n : ℕ) (u v : Fin n → Fin 5 → ℂ),
    Y = ∑ k, pureMat (prodVec (u k) (v k))

theorem diag_XC_one : XC 1 1 = 400 := by
  have h : X 1 1 = 400 := by native_decide
  change cq (X 1 1) = _
  simp [h]

theorem offdiag_XC : XC 0 1 = 0 := by
  have h : X 0 1 = 0 := by native_decide
  change cq (X 0 1) = _
  simp [h]

theorem no_nonzero_pure_multiple (w : A25 → ℂ) (r : ℝ)
    (h : pureMat w = (r : ℂ) • XC) : pureMat w = 0 := by
  by_cases hr : r = 0
  · simp [h,hr]
  have hc : (r : ℂ) ≠ 0 := by exact_mod_cast hr
  have e0 : w 0 * star (w 0) = (r : ℂ) * 25 := by
    have q := congrArg (fun M : Matrix A25 A25 ℂ => M 0 0) h
    simpa only [pureMat, Matrix.smul_apply, smul_eq_mul, diag_XC] using q
  have e1 : w 1 * star (w 1) = (r : ℂ) * 400 := by
    have q := congrArg (fun M : Matrix A25 A25 ℂ => M 1 1) h
    simpa only [pureMat, Matrix.smul_apply, smul_eq_mul, diag_XC_one] using q
  have e01 : w 0 * star (w 1) = 0 := by
    have q := congrArg (fun M : Matrix A25 A25 ℂ => M 0 1) h
    simpa only [pureMat, Matrix.smul_apply, smul_eq_mul, offdiag_XC, mul_zero] using q
  rcases mul_eq_zero.mp e01 with h0 | h1
  · have he : (r : ℂ) * 25 ≠ 0 := mul_ne_zero hc (by norm_num)
    exact False.elim (he (by simpa [h0] using e0.symm))
  · have he : (r : ℂ) * 400 ≠ 0 := mul_ne_zero hc (by norm_num)
    exact False.elim (he (by simpa [h1] using e1.symm))

theorem supplied_gluing_not_separable : ¬ GlueSeparable XC := by
  classical
  rintro ⟨r,u,v,h⟩
  have vanish (i : Fin r) : pureMat (prodVec (u i) (v i)) = 0 := by
    let Y := pureMat (prodVec (u i) (v i))
    let Z := ∑ j ∈ Finset.univ.erase i, pureMat (prodVec (u j) (v j))
    have hsum : Y+Z=XC := by
      rw [h]
      exact Finset.add_sum_erase (Finset.univ : Finset (Fin r))
        (fun j : Fin r => pureMat (prodVec (u j) (v j))) (Finset.mem_univ i)
    have hY : Y.PosSemidef := pure_psd _
    have hZ : Z.PosSemidef := pure_sum_psd _ _ _
    have hYP : (ptLeft Y).PosSemidef := by dsimp [Y]; rw [prod_ppt]; exact pure_psd _
    have hZP : (ptLeft Z).PosSemidef := by dsimp [Z]; rw [pt_pure_sum]; exact pure_sum_psd _ _ _
    obtain ⟨t,_,ht⟩ := supplied_gluing_extreme_ray Y Z hsum hY hZ hYP hZP
    exact no_nonzero_pure_multiple _ _ ht
  have hzero : XC = 0 := by rw [h]; exact Finset.sum_eq_zero fun j _ => vanish j
  have hh := congrArg (fun M : Matrix A25 A25 ℂ => M 0 0) hzero
  change XC 0 0 = 0 at hh
  rw [diag_XC] at hh
  norm_num at hh

#print axioms supplied_gluing_not_separable
end LeanSuite.Glue55
