import Suite.FranklV10Branches
import Suite.FranklPivotEasy

namespace FranklV10Cutoffs
open Real FranklPivotPrice FranklV10Minimal FranklV10Branches
noncomputable section

theorem neglog_strict_scale {s c : ℝ} (hs : 0 < s) (hsc : s < c) (hc : c < 1) :
    (c/s) * (-log (1-s)) < -log (1-c) := by
  have hp : 0 < c := hs.trans hsc
  have hp' : 0 < s/c := by positivity
  have hpd : s/c < 1 := (div_lt_one hp).mpr hsc
  have hd : 0 < 1-s/c := by linarith
  have e : (s/c)*(1-c)+(1-s/c)*1=1-s := by field_simp; ring
  have h := strictConcaveOn_log_Ioi.2
    (show 1-c ∈ Set.Ioi (0:ℝ) from sub_pos.mpr hc)
    (show (1:ℝ) ∈ Set.Ioi 0 by norm_num)
    (by linarith : 1-c ≠ 1) hp' hd (by ring)
  simp only [smul_eq_mul,log_one,mul_zero,add_zero] at h
  rw [e] at h
  have he : (c/s)*(s/c*log (1-c)) = log (1-c) := by
    field_simp <;> ring
  have hh := mul_lt_mul_of_pos_left h (show 0<c/s by positivity)
  rw [he] at hh
  linarith

theorem branch_tie_unique {U W s c : ℝ}
    (hW : 0<W) (hs : 0<s) (hs' : s<1) (hc : 0<c) (hc' : c<1)
    (hsT : U*s=W*(-log (1-s))) (hcT : U*c=W*(-log (1-c))) : s=c := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · have hh := mul_lt_mul_of_pos_left (neglog_strict_scale hs h hc') hW
    have he : W*(c/s*(-log (1-s))) = U*c := by
      rw [← mul_assoc,mul_comm W, mul_assoc, ← hsT]
      field_simp <;> ring
    rw [he,← hcT] at hh
    exact (lt_irrefl _ hh)
  · have hh := mul_lt_mul_of_pos_left (neglog_strict_scale hc h hs') hW
    have he : W*(s/c*(-log (1-c))) = U*s := by
      rw [← mul_assoc,mul_comm W,mul_assoc,← hcT]
      field_simp <;> ring
    rw [he,← hsT] at hh
    exact (lt_irrefl _ hh)

theorem regular_no_tie {m k t : ℝ} (hm : 4 ≤ m) (hk : k=1 ∨ 2 ≤ k)
    (hkm : k ≤ m-2) (ht : 0<t) (ht' : t<1) :
    harmonic k*t < ((m-k)/m)*(-log (1-t)) := by
  have hs := log_lt_sub_one_of_pos (sub_pos.mpr ht') (by linarith : 1-t ≠ 1)
  exact (mul_le_mul_of_nonneg_right (regular_linear_coeff hm hk hkm) ht.le).trans_lt
    (mul_lt_mul_of_pos_left (show t < -log (1-t) by linarith) (div_pos (by linarith) (by linarith)))

theorem terminal_tie_eq {m c : ℝ} (hm : 1<m) (hc : 0<c) (hc' : c<1)
    (hT : harmonic (m-1)*c = ((1:ℝ)/m)*(-log (1-c))) : c=1/m := by
  have hs : 0 < 1/m := by positivity
  have hs' : 1/m < 1 := (div_lt_one (by linarith : 0 < m)).mpr hm
  have hex : 1 - 1/m = (m-1)/m := by field_simp
  have hh : -log (1 - 1/m) = harmonic (m-1) := by
    rw [hex,harmonic,show m-1+1=m by ring, log_div (by linarith : m-1 ≠ 0) (by linarith : m ≠ 0),
      log_div (by linarith : m ≠ 0) (by linarith : m-1 ≠ 0)]
    ring
  apply branch_tie_unique hs hc hc' hs hs' hT
  rw [hh,mul_comm]

/-- Beyond three rows the only admissible nonbinary coefficient of a
support-minimal optimizer is the terminal coefficient, exactly 1/n. -/
theorem optimizer_coefficients {n i : ℕ} {x c : ℕ → ℝ}
    (hn : 4 ≤ n) (hi : i<n-1) (hopt : MinimalOptimizer n x c)
    (ih : ∀ m<n, ∀ y d, Feasible m y d → FranklScalarNoLocalMax.objective m y d ≤ 0) :
    c i=0 ∨ c i=1 ∨ (i=n-2 ∧ c i=1/(n:ℝ)) := by
  rcases coefficient_endpoint_or_tie hopt hi ih with h | h | ht
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  by_cases h0 : c i=0
  · exact Or.inl h0
  by_cases h1 : c i=1
  · exact Or.inr (Or.inl h1)
  have hs := hopt.1.2.2.1 i hi
  have hp : 0<c i := lt_of_le_of_ne hs.1 (Ne.symm h0)
  have hq : c i<1 := lt_of_le_of_ne hs.2 h1
  have hn' : (4:ℝ) ≤ n := by exact_mod_cast hn
  have hlast : i=n-2 := by
    by_cases hne : i=n-2
    · exact hne
    exfalso
    have hin : ((i:ℝ)+1) ≤ (n:ℝ)-2 := by
      have hh : i+1+2 ≤ n := by omega
      have ht' : (i:ℝ)+1+2 ≤ n := by exact_mod_cast hh
      linarith
    have hI : ((i:ℝ)+1)=1 ∨ 2 ≤ (i:ℝ)+1 := by
      by_cases he : i=0
      · simp [he]
      · right
        exact_mod_cast (show 2 ≤ i+1 by omega)
    exact (regular_no_tie hn' hI hin hp hq).ne ht
  have hi' : ((i:ℝ)+1) = (n:ℝ)-1 := by
    have hh : i+1+1=n := by omega
    have ht' : (i:ℝ)+1+1 = n := by exact_mod_cast hh
    linarith
  rw [hi',show (n:ℝ)-((n:ℝ)-1)=1 by ring] at ht
  exact Or.inr (Or.inr ⟨hlast,terminal_tie_eq (by linarith) hp hq ht⟩)
end
end FranklV10Cutoffs
#print axioms FranklV10Cutoffs.optimizer_coefficients
