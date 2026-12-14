import Suite.PrattResumeLargeLinkCover
import Suite.PrattResumeLongParameters
import Suite.PrattResumeAPEventual

namespace Pratt
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 1150000

/-- The manuscript's large-link bound 1/64 on actual prime successors,
    with one negligibly exceptional set per starting dyad. Quantification
    over every finite set gives the infinite nonnegative supremum bound. -/
theorem pratt_manuscript_large_links :
    ∃ b : ℝ, ∃ σ : ℕ, ∃ η : ℝ, 30<b ∧ 0<σ ∧ 0<η ∧ ∃ Q₀ : ℕ, ∀ Q≥Q₀,
      let L := Real.log (Q:ℝ)
      let U := Real.log L
      ∃ E : Finset ℕ, (E.card:ℝ)≤(Q:ℝ)*Real.exp (-(η*L/U)/2) ∧
        ∀ j<Q, (Q+1+j).Prime → j∉E → ∀ T : Finset ℕ,
          (∀ m∈T, (m*(Q+1+j)+1).Prime ∧ (Real.log ((Q+1+j:ℕ):ℝ))^b<(m:ℝ)) →
          (∑ m∈T,prattLogWeight σ (m*(Q+1+j)+1)/prattLogWeight σ (Q+1+j))≤1/64 := by
  classical
  obtain ⟨B,A,hB,hA,hAP⟩ := pratt_manuscript_AP_eventual
  let C := max A (250000*Real.exp 2)
  have hc : 0<C := hA.trans_le (le_max_left _ _)
  have hA' : A≤C := le_max_left _ _
  have hC : 250000*Real.exp 2≤C := le_max_right _ _
  obtain ⟨b,η,σ,hb,hbB,hη,hη4,hσ,hPar⟩ :=
    pratt_long_parameters B C (by linarith) hc
  obtain ⟨Q₀,hQ₀⟩ := hAP η hη hη4
  let Q₁ := max Q₀ ⌈Real.exp (10000+Real.exp 2)⌉₊
  refine ⟨b,σ,η,hb,hσ,hη,Q₁,?_⟩
  intro Q hQ
  let L := Real.log (Q:ℝ)
  let U := Real.log L
  have hQ₀' : Q₀≤Q := (le_max_left _ _).trans hQ
  have hQabs : Real.exp (10000+Real.exp 2)≤(Q:ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast ((le_max_right _ _).trans hQ))
  obtain ⟨hQp,hU2,_⟩ := pratt_ap_large_Q_log_conditions Q hQabs
  have hU : 1≤U := (by norm_num : (1:ℝ)≤2).trans hU2
  have hUp : 0<U := by linarith
  have hLp : 0<L := by
    have HH := Real.log_le_log (Real.exp_pos (10000+Real.exp 2)) hQabs
    rw [Real.log_exp] at HH
    linarith [Real.exp_pos 2]
  have hL : 1≤L := by
    have HH := Real.log_le_sub_one_of_pos hLp
    linarith
  obtain ⟨E,hE,hOff⟩ := hQ₀ Q hQ₀'
  refine ⟨E,hE,?_⟩
  intro j hj hJ hjE T ht
  let q := Q+1+j
  let u := Real.log (q:ℝ)
  let x := b*U/2
  have hQq : Q≤q := by unfold q; omega
  have hQq' : q≤2*Q := by unfold q; omega
  have hLu : L≤u := Real.log_le_log (by exact_mod_cast hQp) (by exact_mod_cast hQq)
  have hu : 0<u := hLp.trans_le hLu
  have huL : u≤2*L := by
    have H := Real.log_le_log (show (0:ℝ)<q by exact_mod_cast hJ.pos)
      (show (q:ℝ)≤((2*Q:ℕ):ℝ) by exact_mod_cast hQq')
    rw [Nat.cast_mul,Nat.cast_ofNat,Real.log_mul (by norm_num) (by exact_mod_cast hQp.ne')] at H
    have H2 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
    change u≤Real.log 2+L at H
    linarith
  have hUu : 2≤u := by
    have hh := Real.exp_le_exp.mpr hU
    rw [show Real.exp U=L from Real.exp_log hLp] at hh
    have HH := Real.add_one_le_exp (1:ℝ)
    linarith
  have hT' (m : ℕ) (hm : m∈T) : 3≤m ∧ (m*q+1).Prime ∧ u^b<(m:ℝ) := by
    obtain ⟨hp,hUp⟩ := ht m hm
    have hM : (2:ℝ)<m := by
      refine hUu.trans_lt ?_
      have H := Real.rpow_le_rpow_of_exponent_le (by linarith : 1≤u) (by linarith : 1≤b)
      rw [Real.rpow_one] at H
      exact H.trans_lt hUp
    exact ⟨(show 2<m by exact_mod_cast hM),hp,hUp⟩
  obtain ⟨S,hS,hDom⟩ := pratt_large_cover q σ T L b hLp hU hLu hb hT'
  obtain ⟨hxU,hx,hW⟩ := hPar U hU
  have hS' (i : ℕ) (hi : i∈S) :
      let M : ℕ := 2^(i+1)
      let v := Real.log (M:ℝ)
      v≤2*L → (dyadicPrimeSuccessorCount M q:ℝ)≤C*(M:ℝ)*
          ((1+(η*L/U)/v)/L+1/(v*(1+Real.log (v/U))^2)) := by
    dsimp only
    intro hV
    let M : ℕ := 2^(i+1)
    let v := Real.log (M:ℝ)
    have Hv : v=((i+1:ℕ):ℝ)*Real.log 2 := by unfold v M; rw [Nat.cast_pow,Nat.cast_ofNat,Real.log_pow]
    have hVLo : x≤v := by rw [Hv]; exact hS i hi
    have hVb : B*U≤v := by
      have HH := mul_le_mul_of_nonneg_right hbB.le hUp.le
      change b*U/2≤v at hVLo
      nlinarith only [HH,hVLo]
    have Hrate := hOff j hj hJ hjE (i+1) hVb hV
    have hv : 0<v := hUp.trans_le ((show U≤x from (by linarith : U≤2*U).trans hxU).trans hVLo)
    have hNN : 0≤((1+(η*L/U)/v)/L+1/(v*(1+Real.log (v/U))^2)) := by positivity
    exact Hrate.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hA' (by positivity)) hNN)
  have HG := pratt_large_link_grid_row S q σ L x η C hJ huL hLp hU hxU hx hη.le hC hσ hS hS'
  exact hDom.trans (HG.trans hW)

#print axioms pratt_manuscript_large_links
end
end Pratt
