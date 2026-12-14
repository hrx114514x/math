import Suite.PrattResumeEarlyActualNearEventual
import Suite.PrattResumeEarlyAPExceptionPower
import Suite.PrattResumeEarlyFarTail
import Suite.PrattResumeEarlyLiteralPUniform
import Suite.PrattResumeEarlyActualLinks

namespace Pratt
open scoped BigOperators Topology
open Filter
noncomputable section
set_option maxHeartbeats 5000000

/-- Actual finite long-link row (1), conditional only on literal P. The
near and far bands use proved internal sieve estimates, not extra assumptions. -/
theorem pratt_early_long_row_one (P : PrattProgressionP) (σ ε D : ℝ)
    (hσ : 0<σ) (hε : 0<ε) (hD : 0<D) :
    ∃ C : ℝ, 0≤C ∧ ∃ Q₀ : ℕ,∀ Q≥Q₀,
    ∃ E : Finset ℕ, (E.card:ℝ)≤C*(Q:ℝ)/(Real.log Q)^D ∧
    ∀ q, q.Prime → Q<q → q≤2*Q→ q∉E →
    ∀ T : Finset ℕ,
      (∀ m∈T,(m*q+1).Prime ∧ (Real.log (q:ℝ))^(3/4:ℝ)≤Real.log (m:ℝ)) →
    (∑ m∈T,prattEarlyWeightRatio σ q (m*q+1))≤1/σ+ε := by
  classical
  let e := ε/3
  have he : 0<e := by positivity
  obtain ⟨η,τ,hη,hη1,hτ,hτ1,QN,HN⟩ := pratt_early_actual_near_eventual σ e hσ he
  let l := Real.log 2
  let K : ℝ := 250000*Real.exp 2
  have hK : 0<K := by positivity
  have hl : 0<l := Real.log_pos (by norm_num)
  obtain ⟨R₀,hRF⟩ := eventually_atTop.mp ((tendsto_rpow_neg_atTop hσ).eventually_lt_const
    (show 0<e*(σ*l)/(K*4^σ) by positivity))
  let R := max 8 R₀
  have hR : 8≤R := le_max_left _ _
  have hR0 : 0<R := by linarith
  have hFar : K*(4/R)^σ/(σ*l)≤e := by
    have G := (hRF R (le_max_right _ _)).le
    have G' := (le_div_iff₀ (by positivity : 0 < K*4^σ)).mp G
    rw [Real.div_rpow (by norm_num) hR0.le, show 4^σ/R^σ=4^σ*(R^σ)⁻¹ by ring, ← Real.rpow_neg hR0.le]
    apply (div_le_iff₀ (by positivity : 0<σ*l)).mpr
    linarith only [G']
  obtain ⟨CP,hCP,QP,HP⟩ :=
    pratt_early_literal_P_bounded_row_uniform P η R D σ e hη (by linarith) (by linarith) hD hσ he
  obtain ⟨QA,HA⟩ := pratt_early_AP_exception_power τ D hτ hD
  refine ⟨CP+1,by linarith,max QN (max QP QA),?_⟩
  intro Q hQ
  obtain ⟨EN,hEN,hn⟩ := HN Q ((le_max_left _ _).trans hQ)
  have hQQ : max QP QA≤Q := (le_max_right _ _).trans hQ
  obtain ⟨EP,_,hEP,hp⟩ := HP Q ((le_max_left _ _).trans hQQ)
  let E := EP ∪ EN.image (fun j=>Q+1+j)
  refine ⟨E,?_,?_⟩
  · have hcard := Finset.card_union_le EP (EN.image (fun j=>Q+1+j))
    have hIm := Finset.card_image_le (s:=EN) (f:=fun j=>Q+1+j)
    have Hc : (E.card:ℝ) ≤ (EP.card:ℝ)+(EN.card:ℝ) := by
      exact_mod_cast (hcard.trans (Nat.add_le_add_left hIm _))
    apply Hc.trans
    have HH := add_le_add hEP (hEN.trans (HA Q ((le_max_right _ _).trans hQQ)))
    convert HH using 1 <;> ring
  intro q hq hqQ hq2 hE T hT
  let j := q-(Q+1)
  have hj : j<Q := by unfold j; omega
  have hqj : Q+1+j=q := by unfold j; omega
  have hjN : j∉EN := fun H => hE (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j,H,hqj⟩))
  have hqP : q∉EP := fun H => hE (Finset.mem_union_left _ H)
  let a := ⌈(q:ℝ)^(1+η)⌉₊
  let b := ⌊(q:ℝ)^R⌋₊
  let r (m:ℕ) := m*q+1
  let w (m:ℕ) := prattEarlyWeightRatio σ q (r m)
  let N := T.filter (fun m=>r m≤a)
  let V := T.filter (fun m=>a<r m)
  let M := V.filter (fun m=>r m≤b)
  let F := V.filter (fun m=>b<r m)
  have hqR : (1:ℝ)<q := by exact_mod_cast hq.one_lt
  have hq0 : (0:ℝ)<q := by linarith
  have ha : (q:ℝ)^(1+η)≤a := Nat.le_ceil _
  have hb : (b:ℝ)≤(q:ℝ)^R := Nat.floor_le (by positivity)
  have hqa : q≤a := by
    have H := (Real.rpow_le_rpow_of_exponent_le hqR.le (show (1:ℝ)≤1+η by linarith)).trans ha
    rw [Real.rpow_one] at H
    exact_mod_cast H
  have hN : (∑ m∈N,w m)≤e := by
    have hq' : (Q+1+j).Prime := by rwa [hqj]
    have hn' := hn j hj hq' hjN N
    rw [hqj] at hn'
    apply hn'
    intro m hm
    have ⟨hmT,hmA⟩ := Finset.mem_filter.mp hm
    have hlt : (a:ℝ)<(q:ℝ)^(1+η)+1 := Nat.ceil_lt_add_one (by positivity)
    have hMq : (m:ℝ)*(q:ℝ)+1≤a := by exact_mod_cast hmA
    have hMp : (m:ℝ)≤(q:ℝ)^η := by
      apply (le_of_mul_le_mul_right ?_ hq0)
      have heq : (q:ℝ)^η*(q:ℝ)=(q:ℝ)^(1+η) := by
        calc
          _ = (q:ℝ)^η*(q:ℝ)^(1:ℝ) := by rw [Real.rpow_one]
          _ = _ := by rw [←Real.rpow_add hq0,add_comm]
      rw [heq]
      linarith only [hMq,hlt]
    refine ⟨(hT m hmT).1,(hT m hmT).2,?_⟩
    rcases Nat.eq_zero_or_pos m with hm0|hm0
    · subst m
      simp only [Nat.cast_zero,Real.log_zero]
      exact mul_nonneg hη.le (Real.log_pos hqR).le
    · have hh := Real.log_le_log (by exact_mod_cast hm0 : (0:ℝ)<m) hMp
      rwa [Real.log_rpow hq0] at hh
  have hF : (∑ m∈F,w m)≤e := by
    apply (pratt_early_actual_far_tail σ R hσ hR q hq F ?_).trans hFar
    intro m hm
    obtain ⟨hmV,hmF⟩ := Finset.mem_filter.mp hm
    refine ⟨(hT m (Finset.mem_filter.mp hmV).1).1,?_⟩
    exact Nat.lt_of_floor_lt hmF
  have hM : (∑ m∈M,w m)≤1/σ+e := by
    by_cases hab : a≤b
    · let W := M.image r
      have hInj : Function.Injective r := by
        intro m n h
        have hh : m*q=n*q := Nat.add_right_cancel h
        exact Nat.eq_of_mul_eq_mul_right hq.pos hh
      have hsum : (∑ m∈M,w m)=∑ p∈W,prattEarlyWeightRatio σ q p := by
        unfold W; rw [Finset.sum_image (fun _ _ _ _ h=>hInj h)]
      rw [hsum]
      apply (pratt_early_actual_links_le_progression σ q a (b-a) hq.one_lt hqa W ?_).trans
      · have HH := hp q hq hqQ hq2 hqP a (b-a) ha (by simpa only [Nat.add_sub_of_le hab] using hb)
        apply HH.trans
        apply add_le_add_right
        rw [pratt_early_scaled_integral σ _ _ hσ (by linarith) (by linarith)]
        apply div_le_div_of_nonneg_right _ hσ.le
        have H := Real.rpow_le_rpow_of_nonpos (show (0:ℝ)<1 by norm_num)
          (show (1:ℝ)≤1+η by linarith) (show -σ≤0 by linarith)
        rw [Real.one_rpow] at H
        exact (sub_le_self _ (Real.rpow_nonneg hR0.le _)).trans H
      · intro p hpw
        obtain ⟨m,hm,rfl⟩ := Finset.mem_image.mp hpw
        obtain ⟨hmV,hmB⟩ := Finset.mem_filter.mp hm
        obtain ⟨hmT,hmA⟩ := Finset.mem_filter.mp hmV
        refine ⟨(hT m hmT).1,?_,hmA,by simpa only [Nat.add_sub_of_le hab] using hmB⟩
        exact ⟨m,by simp [r,Nat.mul_comm]⟩
    · have hz : M=∅ := by
        apply Finset.eq_empty_iff_forall_not_mem.mpr
        intro m hm
        obtain ⟨hmV,hmB⟩ := Finset.mem_filter.mp hm
        exact hab ((Finset.mem_filter.mp hmV).2.le.trans hmB)
      rw [hz,Finset.sum_empty]
      positivity
  have hSplitN : (∑ m∈N,w m)+(∑ m∈V,w m)=∑ m∈T,w m := by
    unfold N V
    simpa only [not_le] using (Finset.sum_filter_add_sum_filter_not (s:=T) (p:=fun m=>r m≤a) w)
  have hSplitF : (∑ m∈M,w m)+(∑ m∈F,w m)=∑ m∈V,w m := by
    unfold M F
    simpa only [not_le] using (Finset.sum_filter_add_sum_filter_not (s:=V) (p:=fun m=>r m≤b) w)
  change (∑ m∈T,w m)≤_
  unfold e at *
  linarith only [hN,hM,hF,hSplitN,hSplitF]

#print axioms pratt_early_long_row_one
end
end Pratt
