import Suite.PrattResumeTinyGrowth
import Suite.PrattResumeTinyStopped
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

namespace Pratt
open Filter
noncomputable section
set_option maxHeartbeats 1800000

private theorem pratt_tiny_growth_scale (b : ℝ) (hb : 0 ≤ b) :
    ∀ᶠ u : ℝ in atTop, 1≤Real.log u ∧
      10*Real.log u*(b*Real.log (2*u)+1)≤u/4 := by
  let C := 40*(2*b+1)
  have hc : 0<C := by unfold C; positivity
  have H := (isLittleO_log_rpow_rpow_atTop (s:=1) 2 (by norm_num)).bound (one_div_pos.mpr hc)
  filter_upwards [H,eventually_ge_atTop (Real.exp 1)] with u hu hu'
  have hup : 0 < u := (Real.exp_pos _).trans_le hu'
  have hlog : 1≤Real.log u := by rw [←Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos _) hu'
  have hlog₂ : Real.log 2 ≤ 1 := by norm_num at * <;> linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have hR : Real.log (2*u)≤2*Real.log u := by
    rw [Real.log_mul (by norm_num) hup.ne']
    linarith only [hlog,hlog₂]
  have hR' : b*Real.log (2*u)+1≤(2*b+1)*Real.log u := by
    have H := mul_le_mul_of_nonneg_left hR hb
    nlinarith only [H,hlog]
  have hU : (Real.log u)^2 ≤ u/C := by
    have E : (Real.log u)^(2:ℝ)=(Real.log u)^2 := Real.rpow_natCast (Real.log u) 2
    rw [E,Real.rpow_one,Real.norm_of_nonneg (sq_nonneg _),Real.norm_of_nonneg hup.le] at hu
    convert hu using 1 <;> ring
  have H₁ := (le_div_iff₀ hc).mp hU
  have H₂ := mul_le_mul_of_nonneg_left hR' (show 0 ≤ 10*Real.log u by linarith only [hlog])
  unfold C at H₁
  constructor
  · exact hlog
  · nlinarith only [H₁,H₂]

theorem pratt_tiny_actual_multiplier_nth (b : ℝ) (q : ℕ) (w : List ℕ)
    (hW : prattTinyWord b q w) (i : ℕ) (hi : i < w.length) :
    ((w[i]:ℕ):ℝ)≤(Real.log (readPrimePath q (w.take i):ℝ))^b := by
  induction w generalizing q i with
  | nil => simp at hi
  | cons m w ih =>
    cases i with
    | zero => exact hW.2.1
    | succ i =>
      simp only [List.getElem_cons_succ,List.take_succ_cons,readPrimePath]
      exact ih _ hW.2.2 _ (by simp at hi; omega)

/-- The manuscript's deterministic quadratic window and O(log log Q)
    multiplier/length bounds, for literal first/second stopping. -/
theorem pratt_tiny_actual_windows_eventual (b : ℝ) (hb : 0 ≤ b) :
    ∃ L₀ : ℝ, ∀ (Q q h : ℕ) (w : List ℕ),
      L₀≤Real.log (Q:ℝ) → Q<q → q ≤ 2*Q →
      (h:ℝ)≤Real.log (Real.log (q:ℝ)) → prattTinyStopped b q h w →
      (w.length:ℝ)≤12*Real.log (Real.log (Q:ℝ)) ∧
      (∀ i,readPrimePath q (w.take i)≤Q*Q) ∧
      (∀ m∈w,Real.log (m:ℝ)≤2*b*Real.log (Real.log (Q:ℝ))) := by
  obtain ⟨u₀,hu₀⟩:=eventually_atTop.mp (pratt_tiny_growth_scale b hb)
  refine ⟨max u₀ (Real.exp 5),fun Q q h w hQ hQq hq hH hW=>?_⟩
  let L := Real.log (Q:ℝ)
  let U := Real.log L
  let u := Real.log (q:ℝ)
  have hL : Real.exp 5≤L := (le_max_right _ _).trans hQ
  have hLp : 0<L := (Real.exp_pos _).trans_le hL
  have hQ0 : 0<Q := by
    by_contra! H
    have E := Nat.eq_zero_of_le_zero H
    norm_num [L,E] at hLp
  have hq₂ : 1 < q := by omega
  have hQp : 0<(Q:ℝ) := by exact_mod_cast hQ0
  have hqp : 0<(q:ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hQu : L≤u := Real.log_le_log hQp (by exact_mod_cast hQq.le)
  have hu : 0 < u := hLp.trans_le hQu
  have H := hu₀ u ((le_max_left _ _).trans (hQ.trans hQu))
  have hLen := pratt_tiny_stopped_length b q h w hq₂ H.1 hH hW
  have hU : 5≤U := by unfold U; rw [←Real.log_exp 5]; exact Real.log_le_log (Real.exp_pos _) hL
  have hlog₂ : Real.log 2 ≤ 1 := by
    have H := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
    norm_num at H
    exact H
  have hUpper := Real.log_le_log hqp (show (q:ℝ)≤2*(Q:ℝ) by exact_mod_cast hq)
  rw [Real.log_mul (by norm_num) hQp.ne'] at hUpper
  have huL : u ≤ 2*L := by
    have H := Real.add_one_le_exp (5:ℝ)
    change u≤Real.log 2+L at hUpper
    linarith only [hUpper,hL,H,hlog₂]
  have hLogU : Real.log u≤U+1 := by
    have H := Real.log_le_log hu huL
    rw [Real.log_mul (by norm_num) hLp.ne'] at H
    change Real.log u≤Real.log 2+U at H
    linarith only [H,hlog₂]
  let d := b*Real.log (2*u)+1
  have hd : 0 ≤ d := by
    unfold d
    have hu₁ : 1 ≤ u := (by norm_num : (1:ℝ)≤2).trans (by linarith [Real.add_one_le_exp (5:ℝ)])
    exact add_nonneg (mul_nonneg hb (Real.log_nonneg (by linarith))) zero_le_one
  have hInc : (w.length:ℝ)*d ≤ u/4 := by
    exact (mul_le_mul_of_nonneg_right hLen hd).trans H.2
  have hGrow (i : ℕ) : Real.log (readPrimePath q (w.take i):ℝ)≤2*L := by
    have H' := pratt_tiny_prefix_log_envelope b u d q w hb hu hd hq₂ le_rfl
      (by
        change u+(w.length:ℝ)*d≤2*u
        apply (add_le_add_left hInc u).trans
        linarith only [hu]) hW.1 i
    have H₀ := Real.add_one_le_exp (5:ℝ)
    change u≤Real.log 2+L at hUpper
    change Real.log (readPrimePath q (w.take i):ℝ)≤u+(w.length:ℝ)*d at H'
    apply (H'.trans (add_le_add_left hInc u)).trans
    linarith only [hUpper,hlog₂,hL,H₀]
  have hLen' : (w.length:ℝ)≤12*U := by
    change (w.length:ℝ)≤10*Real.log u at hLen
    linarith only [hLen,hLogU,hU]
  refine ⟨hLen',fun i=>?_,fun m hm=>?_⟩
  · have H := Real.exp_le_exp.mpr (hGrow i)
    have hR : 0 < readPrimePath q (w.take i) := by
      have H := primePath_doubling (w.take i) q
        (fun m hm=>pratt_tiny_word_multipliers b q w hW.1 _ (List.mem_of_mem_take hm))
      exact (Nat.mul_pos (by positivity) (by omega : 0 < q)).trans_le H
    rw [Real.exp_log (by exact_mod_cast hR),show 2*L=L+L by ring,Real.exp_add,
      show Real.exp L=(Q:ℝ) from Real.exp_log hQp] at H
    exact_mod_cast H
  · obtain ⟨i,hi,rfl⟩:=List.mem_iff_getElem.mp hm
    have hm' : 0 < w[i] := Nat.zero_lt_of_lt (pratt_tiny_word_multipliers b q w hW.1 _ (List.getElem_mem _))
    have hP : 1 < readPrimePath q (w.take i) := by
      have H := primePath_doubling (w.take i) q
        (fun m hm=>pratt_tiny_word_multipliers b q w hW.1 _ (List.mem_of_mem_take hm))
      exact hq₂.trans_le ((Nat.le_mul_of_pos_left _ (by positivity)).trans H)
    have hLp' : 0<Real.log (readPrimePath q (w.take i):ℝ) := Real.log_pos (by exact_mod_cast hP)
    have H := Real.log_le_log (by exact_mod_cast hm') (pratt_tiny_actual_multiplier_nth b q w hW.1 i hi)
    rw [Real.log_rpow hLp'] at H
    have H' := Real.log_le_log hLp' (hGrow i)
    rw [Real.log_mul (by norm_num) hLp.ne'] at H'
    change _≤Real.log 2+U at H'
    have HH := mul_le_mul_of_nonneg_left H' hb
    have HH' := mul_le_mul_of_nonneg_left hlog₂ hb
    nlinarith only [H,HH,HH',mul_nonneg hb (show 0≤U-1 by linarith only [hU])]

#print axioms pratt_tiny_actual_windows_eventual
end
end Pratt
