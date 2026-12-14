import Suite.PrattResumeQuantitativeActualMultiGroupSparseBefore
import Suite.PrattResumeQuantitativeActualRetainedAfterSecondMoment
import Suite.PrattResumeQuantitativeActualBeforeAfterSurvival
import Suite.PrattV40QuantitativeActualRetainedParentRecipLoad

namespace QuantitativePratt
open Filter Classical
open scoped BigOperators ENNReal
noncomputable section
set_option maxHeartbeats 1000000 in
/-- The original before/after extra loss, uniform in the number of retained groups. -/
theorem actual_multi_group_fixed_after_loss (eta : ℝ) (hη : eta < 1/100) :
    ∀ᶠ n : ℕ in atTop, ∀ (P L : Finset ℕ) (hLP : L ⊆ P)
      (hP : ∀ p ∈ P,p.Prime) (hL : ∀ p ∈ L,p.Prime) (h2 : 2 ∈ L)
      (hLdef : L = P.filter (fun p : ℕ => (p:ℝ) ≤ Real.sqrt n))
      (μ : ℝ) (hμ : 1/2 ≤ μ) (hμ' : μ ≤ Real.sqrt (Real.log n))
      (m : ℕ) (b : Pratt.PrattFKLState P) (Q : Finset ℕ) (hn : 0<n),
      let k := ⌈μ⌉₊
      let s := ⌈10*Real.log n/μ⌉₊
      let J := ⌊Real.log n/μ⌋₊
      let T := sourceTargetPrimeUnion n k
      let c := restrictFKLState hLP b
      let G (c : Pratt.PrattFKLState L) := sourceMultiVirtualFinset hL h2 m c n eta s
      let ρ (c : Pratt.PrattFKLState L) := fun t : SmoothHistory L hL m c => (smoothHistoryWeight hL m c t).toReal
      let C (c : Pratt.PrattFKLState L) (j : ℕ) := sourceActualSolidOffset hL m c j
      let hpT := fun p hp => (source_target_union_primes n k p hp).1
      let U := fun c => sourceFullSingleClockMarks T hpT (G c) (ρ c) (fun a => C c (s+a+1)) J
      let M := fun c => sourceFullPairClockMarks T hpT (G c) (ρ c) (fun a => C c (s+a+1)) J
      ∀ (hQ : Q ⊆ Finset.range k) (hT : ∀ i < k,sourceTargetPrimeInterval n i ⊆ P),
      k ≤ 2*Q.card → s+J ≤ m →
      ∀ A : SourceParentRetainedAtPivot hP hLP n k hn Q hQ hT b U M,
      2≤J → (J:ℝ)/n≤1/589824 → 1/2≤∑ t∈G c,ρ c t →
      ∃ p∈Q.biUnion (sourceRetainedParentGroups A),
        let Z := fun t=>natResidueHit p.val (normalizedFKLState b p) (C c (s+1) t)
        (∑' t : SmoothHistory P hP m b,if SourceMultiContinuationBudget hP m b n eta s t
         then smoothHistoryWeight hP m b t else 0) ≤
          ENNReal.ofReal ((∑ t∈(G c).filter (fun t=>Z t=0),ρ c t)-1/1207959552) := by
  filter_upwards [actual_multi_retained_after_second_moment eta hη,
    actual_multi_retained_choose_sparse_before eta hη,
    source_multi_actual_interval_budgets,
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
      (Real.tendsto_log_atTop.eventually (eventually_ge_atTop (4:ℝ))),
    eventually_ge_atTop (24:ℕ)] with n hK hSel hG hLog hn24
  intro P L hLP hP hL h2 hLdef μ hμ hμ' m b Q hn k s J T c G ρ C hpT U M hQ hT hKQ hFit A
    hJ hRemove hMass
  let R := Q.biUnion (sourceRetainedParentGroups A)
  let W := (Finset.range J).image (fun j=>s+j+1)
  let F := R.product W
  have hlo := source_multi_short_clock (Real.log n) μ hLog hμ hμ'
  have hLoad := source_actual_retained_parent_reciprocal_load A J s (by linarith) hKQ
    hlo.1 hlo.2.1 (fun i hi=>⟨(hG μ hμ hμ' i (Finset.mem_range.mp (hQ hi))).1,
      (hG μ hμ hμ' i (Finset.mem_range.mp (hQ hi))).2.1⟩)
  dsimp only at hLoad
  change 1/96 ≤ (∑ i∈(Q.biUnion (sourceRetainedParentGroups A)).product W,(1:ℝ)/i.1.val) ∧
      (∑ i∈(Q.biUnion (sourceRetainedParentGroups A)).product W,(1:ℝ)/i.1.val)≤6 at hLoad
  let B := sourceIsParentMarkedPair hP b (M c)
  let d (i j : P×ℕ) := sourceFiniteJointMass (G c) (ρ c) (C c i.2) (C c j.2)
    i.1.val j.1.val (normalizedFKLState b i.1) (normalizedFKLState b j.1)
  obtain ⟨p,D,hp,hptime,hDF,hsmall,hLD,hLate,hPaid⟩ :=
    hSel P L hLP hP hL h2 hLdef μ hμ hμ' m b Q hn hQ hT hKQ hFit A hJ hRemove
  have hglobal (q : P) (hq : q∈R) : q.val∈T := by
    obtain ⟨g,hg,hq⟩ := Finset.mem_biUnion.mp hq
    exact source_retained_member_in_global A hg hq
  let F₀ : Finset (P×ℕ) := {(p,s+1)}
  let V := ∑ a∈D,(1:ℝ)/a.1.val
  have htest (a : P×ℕ) (ha : a∈F) : (n:ℝ)≤a.1.val ∧ a.2≤m := by
    obtain ⟨hq,ht⟩ := Finset.mem_product.mp ha
    have hpT := source_target_union_primes n k a.1.val (hglobal a.1 hq)
    obtain ⟨j,hj,he⟩ := Finset.mem_image.mp ht
    exact ⟨by exact_mod_cast hpT.2.1,by have := Finset.mem_range.mp hj; omega⟩
  have htest₀ (a : P×ℕ) (ha : a∈F₀) : (n:ℝ)≤a.1.val ∧ a.2≤m := by
    have e : a=(p,s+1) := Finset.mem_singleton.mp ha
    subst a
    exact htest _ hptime
  have hM2 := hK P L hLP hP hL h2 hLdef μ hμ hμ' m b Q hn hQ hT hKQ hFit A D hDF hMass
  have hV : V≤6 := (Finset.sum_le_sum_of_subset_of_nonneg hDF
    (fun (a : P×ℕ) _ _=>show 0≤(1:ℝ)/a.1.val by positivity)).trans hLoad.2
  have hV0 : 0≤V := Finset.sum_nonneg (fun _ _=>by positivity)
  have hV2 : V^2≤(6:ℝ)^2 := pow_le_pow_left₀ hV0 hV 2
  have h128 : (∑ t∈G c,ρ c t*
    (∑ a∈D,natResidueHit a.1.val (normalizedFKLState b a.1) (C c a.2 t))^2)≤128 := by
    change _≤5*V/4+3*V^2+2 at hM2
    linarith only [hM2,hV,hV2]
  have hn1 : (1:ℝ)<n := by exact_mod_cast (show 1<n by omega)
  have hEta : eta≤1/2 := by linarith
  let u := fun a : P×ℕ => (1:ℝ)/a.1.val
  let z := fun t (a : P×ℕ)=>natResidueHit a.1.val (normalizedFKLState b a.1) (C c a.2 t)
  let S := fun a : P×ℕ=>sourceResidueSingleMass (G c) (ρ c) (C c a.2) a.1.val
    (normalizedFKLState b a.1)
  let w := ∑ t∈G c,ρ c t
  let i : P×ℕ := (p,s+1)
  letI hz : ∀ q : P, NeZero q.val := fun q=>⟨(hP _ q.property).ne_zero⟩
  let X := sourceParentPivotDigit hP b
  have hw : w≤1 := actual_history_weight_real_subprobability hL m c (G c)
  have hsingle (a : P×ℕ) (ha : a∈F) : |S a-w*u a|≤u a/4 := by
    obtain ⟨hq,ht⟩ := Finset.mem_product.mp ha
    obtain ⟨g,hg,hq⟩ := Finset.mem_biUnion.mp hq
    exact source_single_good_mark_ledger (G c) (ρ c) (C c a.2) a.1.val (X a.1)
      (source_full_single_marks_avoid_time (G c) (ρ c) (C c) hP hpT b a.1
       (source_retained_member_in_global A hg hq) s J a.2 ht (source_retained_parent_single_unmarked A g hg a.1 hq))
  have hfirst : V/4≤∑ t∈G c,ρ c t*(∑ a∈D,z t a) := by
    rw [(residue_hit_moments (G c) D (ρ c) z).1]
    change V/4≤∑ a∈D,S a
    rw [show V=∑ a∈D,u a from rfl,Finset.sum_div]
    exact Finset.sum_le_sum (fun a ha=>(good_residue_single_bounds _ _ _
      (by unfold u; positivity) hMass hw (hsingle a (hDF ha))).1)
  have hPair (j : P×ℕ) (hj : j∈D) (hb : ¬B p j.1) :
      d i j≤3*u i*u j := by
    have hm : (X p,X j.1) ∉ sourcePairMarkDigits (G c) p.val j.1.val (ρ c) (C c (s+1)) (C c j.2) := by
      intro hm
      have hI := Finset.mem_product.mp hptime
      have hJ := Finset.mem_product.mp (hDF hj)
      exact hb (source_full_pair_marks_cover_time (G c) (ρ c) (C c) hP hpT b p j.1
        (hglobal p hp) (hglobal j.1 hJ.1) (Ne.symm (hLate j hj).1) s J (s+1) j.2 hI.2 hJ.2 hm)
    apply good_residue_pair_bound _ _ _ (S i) (S j) (d i j)
      (by unfold u; positivity) (by unfold u; positivity) hw (hsingle i hptime) (hsingle j (hDF hj))
    exact source_pair_good_mark_ledger (G c) (ρ c) (C c (s+1)) (C c j.2)
      p.val j.1.val (X p) (X j.1) hm
  have hcross : (∑ t∈G c,ρ c t*z t i*(∑ a∈D,z t a)) ≤ V/8 := by
    have ee : (∑ t∈G c,ρ c t*z t i*(∑ a∈D,z t a)) = ∑ j∈D,d i j := by
      simp_rw [Finset.mul_sum]
      exact Finset.sum_comm
    rw [ee]
    have GG : (∑ j∈D,d i j) ≤ ∑ j∈D,(3*u i*u j + (if B p j.1 then d i j else 0)) := by
      apply Finset.sum_le_sum
      intro j hj
      by_cases hh : B p j.1
      · rw [if_pos hh]
        have ha : 0≤3*u i*u j := by unfold u; positivity
        linarith
      · rw [if_neg hh,add_zero]
        exact hPair j hj hh
    rw [Finset.sum_add_distrib,←Finset.mul_sum] at GG
    change _≤ 3*u i*V+(∑ j∈D,if B p j.1 then d i j else 0) at GG
    have ha : 3*u i*V≤(1/16:ℝ)*V := by
      have H := mul_le_mul_of_nonneg_right hsmall hV0
      change u i*V≤(1/48:ℝ)*V at H
      linarith only [H]
    have hb : (1:ℝ)/6144≤V/16 := by
      change (1:ℝ)/384≤V at hLD
      linarith only [hLD]
    change (∑ j∈D,if B p j.1 then d i j else 0)≤1/6144 at hPaid
    linarith only [GG,ha,hb,hPaid]
  have hf' : V/8+V/8≤∑ t∈G c,ρ c t*(∑ a∈D,z t a) := by linarith only [hfirst]
  have E' := actual_multi_before_after_survival hLP hP hL h2 m b n eta s hn1 hEta hLdef
      F₀ D htest₀ (fun a ha=>htest a (hDF ha)) (V/8) (V/8) 128
      (by positivity) (by norm_num)
      hf' (by simpa only [F₀,Finset.sum_singleton,i,z] using hcross) h128
  refine ⟨p,hp,E'.trans (ENNReal.ofReal_le_ofReal ?_)⟩
  have he : (1:ℝ)/1207959552 = ((1/384)/8)^2/128 := by norm_num
  have hd : (1:ℝ)/384≤V := hLD
  have hq : ((1/384:ℝ)/8)^2≤(V/8)^2 :=
    pow_le_pow_left₀ (by norm_num) (div_le_div_of_nonneg_right hd (by norm_num)) 2
  dsimp only at E'
  simp only [F₀,Finset.sum_singleton]
  change _-(V/8)^2/128 ≤ _-1/1207959552
  rw [he]
  linarith only [hq]

/-- The extra clock-side thresholds used by the marked-debit choice
hold uniformly throughout the original variable-μ range. -/
theorem source_multi_original_variable_mu_split_availability :
    ∀ᶠ n : ℕ in atTop, ∀ μ : ℝ, 1/2≤μ → μ≤Real.sqrt (Real.log (n:ℝ)) →
    let J := ⌊Real.log n/μ⌋₊
    2≤J ∧ (J:ℝ)/n≤1/589824 := by
  have hc := tendsto_natCast_atTop_atTop (R:=ℝ)
  have hsmall := Real.isLittleO_log_id_atTop.bound (show 0<(1/1179648:ℝ) by norm_num)
  filter_upwards [hc.eventually hsmall,
    hc.eventually (Real.tendsto_log_atTop.eventually (eventually_ge_atTop (4:ℝ))),
    eventually_ge_atTop (1:ℕ)] with n hsmall hlog hn
  intro μ hμ hμ' J
  have hμ0 : 0<μ := by linarith
  have hlog0 : 0≤Real.log (n:ℝ) := by linarith
  have hn0 : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have hS : 2≤Real.sqrt (Real.log (n:ℝ)) := by
    rw [Real.le_sqrt (by norm_num) hlog0]
    norm_num
    exact hlog
  have hT : 2*μ≤Real.log (n:ℝ) := by
    calc
      _ ≤ 2*Real.sqrt (Real.log (n:ℝ)) := mul_le_mul_of_nonneg_left hμ' (by norm_num)
      _ ≤ Real.sqrt (Real.log (n:ℝ))*Real.sqrt (Real.log (n:ℝ)) :=
        mul_le_mul_of_nonneg_right hS (Real.sqrt_nonneg _)
      _ = _ := Real.mul_self_sqrt hlog0
  have hJlo : 2≤J := by
    apply Nat.le_floor
    simpa [le_div_iff₀ hμ0] using hT
  have hJhi : (J:ℝ)≤2*Real.log n := by
    have a : (J:ℝ) ≤ Real.log n/μ := Nat.floor_le (by positivity)
    apply a.trans
    rw [div_le_iff₀ hμ0]
    have hh := mul_le_mul_of_nonneg_left hμ (by positivity : 0≤2*Real.log (n:ℝ))
    linarith
  have hs : Real.log (n:ℝ) ≤ (1/1179648)*(n:ℝ) := by
    simpa only [Real.norm_eq_abs,id_eq,abs_of_nonneg hlog0,abs_of_pos hn0] using hsmall
  refine ⟨hJlo,(div_le_iff₀ hn0).mpr ?_⟩
  linarith only [hJhi,hs]

#print axioms source_multi_original_variable_mu_split_availability

set_option maxHeartbeats 1000000 in
/-- The original before/after extra loss, uniform in the number of retained groups. -/
theorem actual_multi_group_uniform_extra_after_loss (eta : ℝ) (hη : eta < 1/100) :
    ∀ᶠ n : ℕ in atTop, ∀ (P L : Finset ℕ) (hLP : L ⊆ P)
      (hP : ∀ p ∈ P,p.Prime) (hL : ∀ p ∈ L,p.Prime) (h2 : 2 ∈ L)
      (hLdef : L = P.filter (fun p : ℕ => (p:ℝ) ≤ Real.sqrt n))
      (μ : ℝ) (hμ : 1/2 ≤ μ) (hμ' : μ ≤ Real.sqrt (Real.log n))
      (m : ℕ) (b : Pratt.PrattFKLState P) (Q : Finset ℕ) (hn : 0<n),
      let k := ⌈μ⌉₊
      let s := ⌈10*Real.log n/μ⌉₊
      let J := ⌊Real.log n/μ⌋₊
      let T := sourceTargetPrimeUnion n k
      let c := restrictFKLState hLP b
      let G (c : Pratt.PrattFKLState L) := sourceMultiVirtualFinset hL h2 m c n eta s
      let ρ (c : Pratt.PrattFKLState L) := fun t : SmoothHistory L hL m c => (smoothHistoryWeight hL m c t).toReal
      let C (c : Pratt.PrattFKLState L) (j : ℕ) := sourceActualSolidOffset hL m c j
      let hpT := fun p hp => (source_target_union_primes n k p hp).1
      let U := fun c => sourceFullSingleClockMarks T hpT (G c) (ρ c) (fun a => C c (s+a+1)) J
      let M := fun c => sourceFullPairClockMarks T hpT (G c) (ρ c) (fun a => C c (s+a+1)) J
      ∀ (hQ : Q ⊆ Finset.range k) (hT : ∀ i < k,sourceTargetPrimeInterval n i ⊆ P),
      k ≤ 2*Q.card → s+J ≤ m →
      ∀ A : SourceParentRetainedAtPivot hP hLP n k hn Q hQ hT b U M,
      1/2≤∑ t∈G c,ρ c t →
      ∃ p∈Q.biUnion (sourceRetainedParentGroups A),
        let Z := fun t=>natResidueHit p.val (normalizedFKLState b p) (C c (s+1) t)
        (∑' t : SmoothHistory P hP m b,if SourceMultiContinuationBudget hP m b n eta s t
         then smoothHistoryWeight hP m b t else 0) ≤
          ENNReal.ofReal ((∑ t∈(G c).filter (fun t=>Z t=0),ρ c t)-1/1207959552) := by
  filter_upwards [actual_multi_group_fixed_after_loss eta hη,
      source_multi_original_variable_mu_split_availability] with n hTerminal hClock
  intro P L hLP hP hL h2 hLdef μ hμ hμ' m b Q hn k s J T c G ρ C hpT U M hQ hT hKQ hFit A hMass
  obtain ⟨hJ,hSmall⟩ := hClock μ hμ hμ'
  exact hTerminal P L hLP hP hL h2 hLdef μ hμ hμ' m b Q hn hQ hT hKQ hFit A hJ hSmall hMass

#print axioms actual_multi_group_uniform_extra_after_loss

#print axioms actual_multi_group_fixed_after_loss
end
end QuantitativePratt
