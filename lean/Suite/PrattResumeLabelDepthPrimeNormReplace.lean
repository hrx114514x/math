import Suite.PrattResumeLabelPrimeGlobalLower
import Suite.PrattResumeLabelDepthPrimitive
namespace Pratt
open Filter MeasureTheory Set
open scoped BigOperators Classical Topology
noncomputable section
set_option maxHeartbeats 1700000

/-- Replacing log p by the enclosing real cutoff in normalized means. A
literal low-prime split at exp(u-2log u) gives a transparent O(log u/u)
bound, needing only the proved conditional elementary prime lower bound. -/
theorem pratt_label_depth_actual_normalization_replace (H : PrattLabelsExternalH) (B : ℝ) (hB : 0≤B) :
    ∀ᶠ u : ℝ in atTop, ∀ F : ℕ→ℂ,(∀ q,q.Prime→‖F q‖≤B*Real.log (q:ℝ)) →
      ((∑ p∈prattLabelExpPrimeCut u,
        ‖F p/(Real.log (p:ℝ):ℂ)-F p/(u:ℂ)‖)/((prattLabelExpPrimeCut u).card:ℝ))≤
        B*(2*Real.log u+6)/u := by
  filter_upwards [eventually_ge_atTop (1:ℝ),pratt_labels_prime_count_real_lower H] with u hu hPc
  intro F hF
  let P := prattLabelExpPrimeCut u
  let v := u-2*Real.log u
  let S := P.filter (fun p:ℕ=>Real.log (p:ℝ)<v)
  have hu₀ : 0<u := by linarith
  have hLog : 0≤Real.log u := Real.log_nonneg hu
  have hN : 0<(P.card:ℝ) := (show (0:ℝ)<Real.exp u/(6*u) by positivity).trans_le hPc
  have hP (p : ℕ) (hp : p∈P) : p.Prime ∧ 0<Real.log (p:ℝ) ∧ Real.log (p:ℝ)≤u := by
    obtain ⟨hp,hq⟩:=Finset.mem_filter.mp hp
    have hp₀ : 0<(p:ℝ) := by exact_mod_cast hq.pos
    have hp₁ : (1:ℝ)<p := by exact_mod_cast hq.one_lt
    have hpu := (Nat.le_floor_iff (Real.exp_pos u).le).mp (Finset.mem_Icc.mp hp).2
    exact ⟨hq,Real.log_pos hp₁,Real.exp_le_exp.mp ((Real.exp_log hp₀).le.trans hpu)⟩
  let w (p : ℕ) := ‖F p/(Real.log (p:ℝ):ℂ)-F p/(u:ℂ)‖
  have hPoint (p : ℕ) (hp : p∈P) : w p≤B*((u-Real.log (p:ℝ))/u) := by
    obtain ⟨hq,hl,hl'⟩:=hP p hp
    let L := Real.log (p:ℝ)
    have hU' : (u:ℂ)≠0 := Complex.ofReal_ne_zero.mpr hu₀.ne'
    have hL' : (L:ℂ)≠0 := Complex.ofReal_ne_zero.mpr hl.ne'
    have hd : F p/(L:ℂ)-F p/(u:ℂ)=(F p/(L:ℂ))*((u:ℂ)-(L:ℂ))/(u:ℂ) := by
      field_simp [hL',hU']
      ring
    change ‖F p/(L:ℂ)-F p/(u:ℂ)‖≤B*((u-L)/u)
    rw [hd,norm_div,norm_mul,norm_div,←Complex.ofReal_sub]
    have hlL : 0<L := hl
    have hleL : L≤u := hl'
    simp only [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hlL,abs_of_pos hu₀,
      abs_of_nonneg (sub_nonneg.mpr hleL)]
    have hB' : ‖F p‖/L≤B := (div_le_iff₀ hl).mpr (hF p hq)
    calc
      ‖F p‖/L*(u-L)/u ≤ B*(u-L)/u := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hB' (sub_nonneg.mpr hl')) hu₀.le
      _ = B*((u-L)/u) := by ring
  have hBound (p : ℕ) (hp : p∈P) :
      w p≤B*(2*Real.log u/u)+(if p∈S then B else 0) := by
    by_cases h : p∈S
    · rw [if_pos h]
      have hpL := (hP p hp).2.1
      have h1 : (u-Real.log (p:ℝ))/u≤1 := (div_le_one hu₀).mpr (by linarith)
      have hT : 0≤B*(2*Real.log u/u) := by positivity
      exact ((hPoint p hp).trans ((mul_le_mul_of_nonneg_left h1 hB).trans_eq (mul_one B))).trans
        (le_add_of_nonneg_left hT)
    · rw [if_neg h,add_zero]
      have hpv : v≤Real.log (p:ℝ) := by
        exact le_of_not_gt (fun hvp=>h (Finset.mem_filter.mpr ⟨hp,hvp⟩))
      unfold v at hpv
      exact (hPoint p hp).trans (mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right (by linarith) hu₀.le) hB)
  have hSub : S⊆Finset.Icc 1 ⌊Real.exp v⌋₊ := by
    intro p hp
    obtain ⟨hp,hv⟩:=Finset.mem_filter.mp hp
    have hq := (hP p hp).1
    have hp₀ : 0<(p:ℝ) := by exact_mod_cast hq.pos
    apply Finset.mem_Icc.mpr
    refine ⟨hq.pos,(Nat.le_floor_iff (Real.exp_pos v).le).mpr ?_⟩
    exact (Real.exp_log hp₀).symm.le.trans (Real.exp_le_exp.mpr hv.le)
  have hS : (S.card:ℝ)≤Real.exp v := by
    have hh := Finset.card_le_card hSub
    rw [Nat.card_Icc,add_tsub_cancel_right] at hh
    exact (show (S.card:ℝ)≤⌊Real.exp v⌋₊ by exact_mod_cast hh).trans
      (Nat.floor_le (Real.exp_pos v).le)
  have hRatio : (S.card:ℝ)/(P.card:ℝ)≤6/u := by
    refine ((div_le_div_of_nonneg_right hS hN.le).trans
      (div_le_div_of_nonneg_left (Real.exp_pos v).le (by positivity) hPc)).trans_eq ?_
    unfold v
    rw [Real.exp_sub,show 2*Real.log u=(2:ℕ)*Real.log u by push_cast; ring,
      Real.exp_nat_mul,Real.exp_log hu₀]
    field_simp [hu₀.ne',(Real.exp_pos u).ne']
    <;> ring
  have hSum := Finset.sum_le_sum hBound
  have hIf : (∑ p∈P,if p∈S then B else 0)=(S.card:ℝ)*B := by
    rw [←Finset.sum_filter]
    have HH : P.filter (fun p=>p∈S)=S := by
      ext p
      simp only [Finset.mem_filter,S]
      tauto
    rw [HH,Finset.sum_const,nsmul_eq_mul]
  rw [Finset.sum_add_distrib,hIf,Finset.sum_const,nsmul_eq_mul] at hSum
  refine (div_le_div_of_nonneg_right hSum hN.le).trans ?_
  rw [add_div,show (P.card:ℝ)*(B*(2*Real.log u/u))/(P.card:ℝ)=B*(2*Real.log u/u) by field_simp [hN.ne']; ring,
    show (S.card:ℝ)*B/(P.card:ℝ)=B*((S.card:ℝ)/(P.card:ℝ)) by ring]
  exact (add_le_add_left (mul_le_mul_of_nonneg_left hRatio hB) _).trans_eq (by ring)

#print axioms pratt_label_depth_actual_normalization_replace
end
end Pratt
