import Suite.PrattResumeEarlyActualNearSet
import Suite.PrattResumeAPEventual

namespace Pratt
open scoped BigOperators
open Filter
noncomputable section
set_option maxHeartbeats 4000000

/-- The actual near portion of the long-link row as small as desired, outside
the genuine moderate-progression exception set, independently of P. -/
theorem pratt_early_actual_near_eventual (σ ε : ℝ) (hσ : 0<σ) (hε : 0<ε) :
    ∃ η τ : ℝ, 0<η ∧ η≤1/4 ∧ 0<τ ∧ τ≤1/4 ∧
    ∃ Q₀ : ℕ, ∀ Q≥Q₀,
    ∃ E : Finset ℕ,
      (E.card:ℝ)≤(Q:ℝ)*Real.exp (-(τ*Real.log Q/Real.log (Real.log Q))/2) ∧
      ∀ j<Q, (Q+1+j).Prime → j∉E →
      ∀ T : Finset ℕ, (∀ m∈T, (m*(Q+1+j)+1).Prime ∧
        (Real.log (Q+1+j:ℕ))^(3/4:ℝ)≤Real.log m ∧
        Real.log m≤η*Real.log (Q+1+j:ℕ)) →
      (∑ m∈T,prattEarlyWeightRatio σ (Q+1+j) (m*(Q+1+j)+1))≤ε := by
  classical
  obtain ⟨B,A,hB,hA,H⟩ := pratt_manuscript_AP_eventual
  let l := Real.log 2
  have hl : 0<l := Real.log_pos (by norm_num)
  let η := min (1/4:ℝ) (ε*l/(6*A))
  let τ := min (1/4:ℝ) (ε*l/(15*A))
  have hη : 0<η := lt_min (by norm_num) (by positivity)
  have hτ : 0<τ := lt_min (by norm_num) (by positivity)
  have hη' : η≤1/4 := min_le_left _ _
  have hτ' : τ≤1/4 := min_le_left _ _
  have hηB : 2*η/l≤ε/(3*A) := by
    have HH := (le_div_iff₀ (by positivity : 0<6*A)).mp (min_le_right (1/4:ℝ) (ε*l/(6*A)))
    apply (div_le_div_iff₀ hl (by positivity : 0<3*A)).mpr
    linarith only [HH]
  have hτB : 5*τ/l≤ε/(3*A) := by
    have HH := (le_div_iff₀ (by positivity : 0<15*A)).mp (min_le_right (1/4:ℝ) (ε*l/(15*A)))
    apply (div_le_div_iff₀ hl (by positivity : 0<3*A)).mpr
    linarith only [HH]
  obtain ⟨Q₁,H₁⟩ := H τ hτ hτ'
  let K := max (2*B) (max (8*l) (4*Real.exp (3*A/(ε*l))))
  let D := Real.exp (max 1 (4*K))
  have hD (t : ℝ) (ht : D≤t) : K≤t^(3/4:ℝ)/Real.log t := by
    have ht0 := (Real.exp_pos (max 1 (4*K))).trans_le ht
    have hL := (Real.le_log_iff_exp_le ht0).mpr ht
    have h1 : 1≤Real.log t := (le_max_left _ _).trans hL
    have h4 : 4*K≤Real.log t := (le_max_right _ _).trans hL
    have hL0 : 0<Real.log t := by linarith
    have hA := Real.pow_div_factorial_le_exp ((3/4:ℝ)*Real.log t) (by positivity) 2
    norm_num at hA
    rw [mul_comm,← Real.rpow_def_of_pos ht0] at hA
    apply (le_div_iff₀ hL0).mpr
    nlinarith only [hA, mul_le_mul_of_nonneg_right h4 hL0.le, sq_nonneg (Real.log t)]
  let Q₀ := max Q₁ ⌈Real.exp (max D (Real.exp 1))⌉₊
  refine ⟨η,τ,hη,hη',hτ,hτ',Q₀,?_⟩
  intro Q hQ
  let L := Real.log (Q:ℝ)
  let U := Real.log L
  let x := L^(3/4:ℝ)/2
  have hQL : Real.exp (max D (Real.exp 1))≤(Q:ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right Q₁ ⌈Real.exp (max D (Real.exp 1))⌉₊).trans hQ)
  have hLmax := (Real.le_log_iff_exp_le ((Real.exp_pos _).trans_le hQL)).mpr hQL
  have hL : 0<L := (Real.exp_pos _).trans_le ((le_max_right _ _).trans hLmax)
  have hU : 1≤U := (Real.le_log_iff_exp_le hL).mpr ((le_max_right _ _).trans hLmax)
  have hU0 : 0<U := by linarith
  have hK := (le_div_iff₀ hU0).mp (hD L ((le_max_left _ _).trans hLmax))
  have hxB : B*U≤x := by
    have g : 2*B≤K := le_max_left _ _
    have G := mul_le_mul_of_nonneg_right g hU0.le
    unfold x
    linarith [G.trans hK]
  have hx4 : 4*l≤x := by
    have G : 8*l≤K := (le_max_left _ _).trans (le_max_right _ _)
    have G' := mul_le_mul G hU (by norm_num : (0:ℝ)≤1) ((by positivity : 0≤8*l).trans G)
    unfold x
    linarith [G'.trans hK]
  have hxU : 2*U≤x := (mul_le_mul_of_nonneg_right (by linarith) hU0.le).trans hxB
  have hPot : largeLinkLogPotential U (x/2)/l≤ε/(3*A) := by
    have G : 4*Real.exp (3*A/(ε*l))≤K := (le_max_right _ _).trans (le_max_right _ _)
    have G' := (mul_le_mul_of_nonneg_right G hU0.le).trans hK
    have hArg : Real.exp (3*A/(ε*l))≤(x/2)/U := by
      apply (le_div_iff₀ hU0).mpr
      unfold x
      linarith
    have hLog := (Real.le_log_iff_exp_le ((Real.exp_pos _).trans_le hArg)).mpr hArg
    have hLog0 : 0<Real.log ((x/2)/U) := (by positivity : 0<3*A/(ε*l)).trans_le hLog
    unfold largeLinkLogPotential
    rw [inv_eq_one_div,div_div]
    have hden : 0<(1+Real.log (x/2/U))*l := by positivity
    apply (div_le_div_iff₀ hden (by positivity : 0<3*A)).mpr
    have G'' := (div_le_iff₀ (by positivity : 0<ε*l)).mp hLog
    nlinarith only [G'',mul_pos hε hl]
  obtain ⟨E,hE,R⟩ := H₁ Q ((le_max_left _ _).trans hQ)
  refine ⟨E,hE,?_⟩
  intro j hj hq hjE T hT
  let q := Q+1+j
  let u := Real.log (q:ℝ)
  have hqL : L≤u := Real.log_le_log ((Real.exp_pos _).trans_le hQL) (by exact_mod_cast (show Q≤q by unfold q;omega))
  have hqU : u≤2*L := by
    have hQ2 : (2:ℝ)≤Q := by
      have H₂ : 1≤L := (Real.one_le_exp_iff.mpr zero_le_one).trans ((le_max_right _ _).trans hLmax)
      have hE₂ : (2:ℝ)≤Real.exp 1 := by linarith [Real.add_one_le_exp (1:ℝ)]
      exact hE₂.trans ((Real.le_log_iff_exp_le ((Real.exp_pos _).trans_le hQL)).mp H₂)
    have hQ0 : (0:ℝ)<Q := by linarith
    have hq2Q : (q:ℝ)≤2*(Q:ℝ) := by exact_mod_cast (show q≤2*Q by unfold q; omega)
    have HH := Real.log_le_log (show (0:ℝ)<q by exact_mod_cast hq.pos) hq2Q
    rw [Real.log_mul (by norm_num) hQ0.ne'] at HH
    have HH' := Real.log_le_log (by norm_num : 0<(2:ℝ)) hQ2
    change Real.log q≤2*Real.log Q
    linarith
  have hu : 0<u := hL.trans_le hqL
  have hY : 2*η*L≤2*L := by
    exact mul_le_mul_of_nonneg_right (by linarith) hL.le
  have hT' (m : ℕ) (hm : m∈T) : 3≤m∧(m*q+1).Prime∧x+l≤Real.log m∧Real.log m≤2*η*L := by
    obtain ⟨hp,hlo,hhi⟩ := hT m hm
    have G : L^(3/4:ℝ)≤Real.log m := (Real.rpow_le_rpow hL.le hqL (by norm_num)).trans hlo
    have G' : x+l≤Real.log m := by unfold x at *; linarith
    have hp3 : 3≤m := by
      by_contra! Hbad
      have hlogm : Real.log m≤l := by
        by_cases hm0 : m=0
        · subst m; simp [hl.le]
        · have hm2 : m≤2 := Nat.le_of_lt_succ Hbad
          exact Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero hm0) (by exact_mod_cast hm2)
      linarith
    exact ⟨hp3,hp,G',hhi.trans (by nlinarith only [mul_le_mul_of_nonneg_left hqU hη.le])⟩
  have hSum := pratt_early_actual_near_set σ hσ q hq L x (2*η*L) τ A hL hU hxU hx4
    (by positivity) hY hτ.le hA.le T hT' (fun i hV hYu =>
      R j hj hq hjE (i+1) (hxB.trans hV) (hYu.trans hY))
  apply hSum.trans
  have h1 : 2*η*L/(l*L) = 2*η/l := by
    field_simp [hl.ne',hL.ne'] <;> ring
  change A*(2*η*L/(l*L)+5*τ/l+largeLinkLogPotential U (x/2)/l)≤ε
  rw [h1]
  apply (mul_le_mul_of_nonneg_left (add_le_add (add_le_add hηB hτB) hPot) hA.le).trans_eq
  field_simp [hA.ne']
  <;> ring

#print axioms pratt_early_actual_near_eventual
end
end Pratt
