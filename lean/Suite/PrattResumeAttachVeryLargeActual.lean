import Suite.PrattResumeAttachHugeFirstWindows
import Suite.PrattResumeAttachHugeBlockEmbed
import Mathlib.Data.Nat.Log

namespace Pratt
open Filter
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 2300000
theorem pratt_attach_very_large_actual (b τ ε : ℝ) (hb : 0≤b) (hτ : 0≤τ) (hε : 0<ε) :
    ∃ L₀ : ℝ, ∀ Q q : ℕ, 0<Q → Q<q → q≤2*Q → L₀≤Real.log (Q:ℝ) →
      ∀ h : ℕ→ℕ, (∀ r : ℕ, 1≤Real.log (r:ℝ) → (h r:ℝ)≤Real.log (Real.log (r:ℝ))) →
      ∀ S : Finset (ℕ×List ℕ),
       (∀ z∈S,2≤z.1 ∧ Real.sqrt (Real.log (Q:ℝ))<Real.log (z.1:ℝ) ∧ z.2≠[] ∧
          (prattTinyBefore b (z.1*q+1) z.2 ∨ prattTinyAfterEarly b (z.1*q+1) (h (z.1*q+1)) z.2) ∧
          ∀ i ≤ z.2.length,(readPrimePath (z.1*q+1) (z.2.take i)).Prime) →
      ∑ z∈S,prattAttachTrueWeight q τ (z.1::z.2) < ε := by
  classical
  obtain ⟨V₀,HW⟩:=pratt_attach_huge_first_windows b hb
  obtain ⟨N,HN⟩:=pratt_attach_very_large 5 (10*b) 51 τ ε (by norm_num) (by positivity) (by norm_num) hτ hε
  obtain ⟨N₁,HN₁⟩:=eventually_atTop.mp
    ((tendsto_natCast_atTop_atTop.atTop_mul_const (Real.log_pos (by norm_num : (1:ℝ)<2))).eventually (eventually_ge_atTop V₀))
  let N₂ := max N N₁
  let L₀ := ((N₂:ℝ)+1)^2
  refine ⟨L₀,fun Q q hQ hQq hq hL h hh S hs=>?_⟩
  let f (z : ℕ×List ℕ) := (z.1-1).log2
  let D := S.image f
  let T (i : ℕ) := S.filter (fun z=>f z=i)
  let J (i : ℕ) := (T i).image (fun z=>z.2.length)
  let H (i : ℕ) := Finset.Icc 2 ⌊Real.exp ((10*b)*Real.log ((i:ℝ)*Real.log 2))⌋₊
  have hℓ₂ : Real.log 2≤1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have hdyad (z : ℕ×List ℕ) (hz : z∈S) : 2^f z<z.1 ∧ z.1≤2*2^f z := by
    have hM := (hs z hz).1
    have hM' : z.1-1≠0 := by omega
    have H₁ := (Nat.le_log2 hM').mp (show f z≤(z.1-1).log2 by rfl)
    have H₂ := (Nat.log2_lt hM').mp (show (z.1-1).log2<f z+1 by dsimp [f]; omega)
    rw [pow_succ] at H₂
    constructor <;> omega
  have hbase (z : ℕ×List ℕ) (hz : z∈S) : N₂≤f z := by
    by_contra! Hbad
    have hm := (hdyad z hz).2
    have hmp : 0<(z.1:ℝ) := by exact_mod_cast (show 0<z.1 from (by norm_num : 0<2).trans_le (hs z hz).1)
    have HH := Real.log_le_log hmp (show (z.1:ℝ)≤2*(2:ℝ)^f z by exact_mod_cast hm)
    rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow] at HH
    have hif : (f z:ℝ)≤N₂ := by exact_mod_cast Hbad.le
    have hMul := mul_le_mul_of_nonneg_left hℓ₂ (show 0≤(f z:ℝ) by positivity)
    have Hsqrt : (N₂:ℝ)+1≤Real.sqrt (Real.log (Q:ℝ)) :=
      (Real.le_sqrt (by positivity) (by positivity : 0≤Real.log (Q:ℝ))).mpr hL
    have Hhuge := (hs z hz).2.1
    linarith only [hℓ₂,hMul,HH,Hsqrt,Hhuge,hif]
  have hW (z : ℕ×List ℕ) (hz : z∈S) :
      (q:ℝ)≤Real.exp (5*((f z:ℝ)*Real.log 2)^2) ∧
      ((z.2.length+1:ℕ):ℝ)≤51*Real.log ((f z:ℝ)*Real.log 2) ∧
      ∀ a∈z.2,a∈H (f z) ∧ 2≤a := by
    have hv : Real.log (((2:ℕ)^f z:ℕ):ℝ)=(f z:ℝ)*Real.log 2 := by
      rw [Nat.cast_pow,Nat.cast_ofNat,Real.log_pow]
    obtain ⟨hm₁,hm₂⟩:=hdyad z hz
    have HZ := hs z hz
    have hr : (z.1*q+1).Prime := HZ.2.2.2.2 0 (by omega)
    have hQbig : 1≤Real.log ((z.1*q+1:ℕ):ℝ) := by
      have hL' : 1≤Real.log (Q:ℝ) := by
        change ((N₂:ℝ)+1)^2≤Real.log (Q:ℝ) at hL
        nlinarith only [hL,show 0≤(N₂:ℝ) by positivity,sq_nonneg (N₂:ℝ)]
      have hQR : Q≤z.1*q+1 :=
        hQq.le.trans ((Nat.le_mul_of_pos_left _ (by omega : 0<z.1)).trans (Nat.le_add_right _ _))
      exact hL'.trans (Real.log_le_log (by exact_mod_cast hQ) (by exact_mod_cast hQR))
    obtain ⟨HQ,HL,HM⟩:=HW Q (2^f z) q z.1 (h (z.1*q+1)) hQ hQq hq hm₁ hm₂
      (by rw [hv]; exact HN₁ _ ((le_max_right _ _).trans (hbase z hz)))
      HZ.2.1 hr (hh _ hQbig) z.2 HZ.2.2.2.1 HZ.2.2.2.2
    rw [hv] at HQ HL HM
    refine ⟨HQ,HL,fun a ha=>?_⟩
    have Hₐ := HM a ha
    exact ⟨Finset.mem_Icc.mpr ⟨Hₐ.1,Nat.le_floor Hₐ.2⟩,Hₐ.1⟩
  have Hbound := HN q (by omega) D J H
    (fun i hi=>by obtain ⟨z,hz,rfl⟩:=Finset.mem_image.mp hi; exact (le_max_left _ _).trans (hbase z hz))
    (fun i hi=>by obtain ⟨z,hz,rfl⟩:=Finset.mem_image.mp hi; exact (hW z hz).1)
    (fun i hi j hj=>by
      obtain ⟨z,hz,rfl⟩:=Finset.mem_image.mp hj
      have HT := Finset.mem_filter.mp hz
      refine ⟨Nat.pos_iff_ne_zero.mpr (fun E=>(hs z HT.1).2.2.1 (List.length_eq_zero_iff.mp E)),?_⟩
      rw [←HT.2]
      exact (hW z HT.1).2.1)
    (fun i hi m hm=>⟨(Finset.mem_Icc.mp hm).1,
      (Nat.cast_le.mpr (Finset.mem_Icc.mp hm).2).trans (Nat.floor_le (Real.exp_pos _).le)⟩)
  apply lt_of_le_of_lt _ Hbound
  rw [←Finset.sum_fiberwise_of_maps_to (show ∀ z∈S,f z∈D from fun z hz=>Finset.mem_image_of_mem _ hz)]
  apply Finset.sum_le_sum
  intro i hi
  change (∑ z∈T i,_) ≤ _
  rw [←Finset.sum_fiberwise_of_maps_to (show ∀ z∈T i,z.2.length∈J i from fun z hz=>Finset.mem_image_of_mem _ hz)]
  apply Finset.sum_le_sum
  intro j hj
  apply pratt_attach_huge_block_embed (2^i) q j _ (H i) τ hτ (by omega)
  intro z hz
  obtain ⟨hzT,hzl⟩:=Finset.mem_filter.mp hz
  obtain ⟨hzS,hzi⟩:=Finset.mem_filter.mp hzT
  have H₁ := hdyad z hzS
  have H₂ := hW z hzS
  rw [hzi] at H₁ H₂
  exact ⟨H₁.1,H₁.2,hzl,fun a ha=>(H₂.2.2 a ha).1,fun a ha=>(H₂.2.2 a ha).2,(hs z hzS).2.2.2.2⟩

#print axioms pratt_attach_very_large_actual
end
end Pratt
