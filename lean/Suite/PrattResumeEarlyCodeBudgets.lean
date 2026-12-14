import Suite.PrattResumeEarlyConcreteCodes
import Suite.PrattResumeEarlyLongGateFinite
import Suite.PrattResumeEarlyLongWordPayment
import Suite.PrattResumeEarlyMarkedBudget

namespace Pratt
open Filter Set Classical
open scoped Topology BigOperators
noncomputable section
set_option maxHeartbeats 17500000

private theorem pratt_early_weight_nonneg' (σ : ℝ) (q : ℕ) : 0≤prattEarlyWeight σ q :=
  div_nonneg (by norm_num) (mul_nonneg (by positivity) (Real.rpow_nonneg (Real.log_natCast_nonneg _) _))

private theorem pratt_early_product_weight_ratio (σ : ℝ) (q p : ℕ) (hq : q.Prime) :
    prattEarlyWeight σ p=prattEarlyWeight σ q*prattEarlyWeightRatio σ q p := by
  have H : 0<prattEarlyWeight σ q := div_pos (by norm_num)
    (mul_pos (by exact_mod_cast hq.pos) (Real.rpow_pos_of_pos (Real.log_pos (by exact_mod_cast hq.one_lt)) _))
  change prattEarlyWeight σ p=prattEarlyWeight σ q*(prattEarlyWeight σ p/prattEarlyWeight σ q)
  field_simp [H.ne']

private theorem pratt_early_prime_weight_times_mass (z σ : ℝ) (q : ℕ) (hq : q.Prime) :
    prattEarlyWeight σ q*prattFullEarlyMass z q=prattEarlySeriesTerm z σ q := by
  simp [prattEarlyWeight,prattEarlySeriesTerm,hq,div_eq_mul_inv,mul_comm]

private theorem pratt_early_word_prefix_sum_mul (z σ : ℝ) (s : ℕ) (hs : s.Prime)
    (G : ℝ) :
    (∑ v∈prattEarlyChainWords s s,prattEarlyWeight σ s*z^v.length*G)=
      prattEarlySeriesTerm z σ s*G := by
  rw [←Finset.sum_mul,←Finset.mul_sum,←pratt_full_mass_eq_weighted_words,
    pratt_early_prime_weight_times_mass z σ s hs]

theorem pratt_early_code_budgets
    (P : PrattProgressionP) (Good : ℕ→Prop) (c z σ ε K : ℝ) (I : ℕ)
    (hc : 0<c) (hz : 0<z) (hz1 : z<1) (hσ : 0<σ) (hε : 0<ε) (hK : 0<K)
    (hGate : PrattEarlyIntermediateGate Good)
    (hSparse : ∀ᶠ i : ℕ in atTop, let Q := (2:ℕ)^i
      ((((Finset.Ioc Q (2*Q)).filter (fun q=>q.Prime ∧ ¬Good q)).card):ℝ) ≤
        (Q:ℝ)*Real.exp (-c*(Real.log (Q:ℝ))^(1/16:ℝ)))
    (hRet : ∀ q, q.Prime →
      let F := fun i : ℕ=>if I ≤ i then prattEarlyRetainedLongSuffixDyad Good q i else 0
      Summable F)
    (hSmall : ∀ᶠ q : ℕ in atTop, q.Prime →
      (∑' i,if I ≤ i then prattEarlyRetainedLongSuffixDyad Good q i else 0)≤ε) :
    ∃ C : ℝ, ∀ N : ℕ,
      (∑ c∈prattEarlyCodes Good K I N,prattEarlyCodePay z σ c)≤
        C+(z*(1/σ+ε)+z*ε)*(∑ q∈Finset.range N,prattEarlySeriesTerm z σ q) := by
  let A := fun p=>(prattEarlyChainWords p p).filter
    (fun u=>Real.log (p:ℝ)≤K*(1+(u.length:ℝ))^44)
  have hA := pratt_early_discarded_long_words_summable z σ K hz hz1 hσ.le hK A
    (fun p=>Finset.filter_subset _ _) (fun p v hv=>(Finset.mem_filter.mp hv).2)
  have hE := pratt_early_empty_root_budget_summable σ hσ
  have hR := pratt_early_retained_root_budget_summable Good hGate σ hσ
  have hM := pratt_early_marked_short_dyad_budget_summable Good c z σ hc hz.le hz1.le hσ hSparse
  obtain ⟨Glong,hGL,hBL⟩ := pratt_early_actual_long_gate_and_bad_summable P z σ ε hz.le hz1.le hσ hε
  obtain ⟨Q₀,hQ₀⟩ := eventually_atTop.mp hSmall
  let C_A := ∑' p,if p.Prime then prattEarlyWeight σ p*(∑ u∈A p,z^u.length) else 0
  let C_E := ∑' i : ℕ,∑ q∈prattSparsePrimeDyad ((2:ℕ)^i),prattEarlyWeight σ q
  let C_R := ∑' i : ℕ,prattEarlyRetainedRootDyad Good σ i
  let C_M := ∑' i : ℕ,∑ s∈((Finset.Ioc ((2:ℕ)^i) (2*(2:ℕ)^i)).filter
      (fun q=>q.Prime ∧ ¬Good q)),prattEarlyMarkedShortCost z σ s
  let C_L := z*(∑' q,prattEarlyActualLongBadCost z σ Glong q)
  let C_T := z*∑ q∈(Finset.range Q₀).filter Nat.Prime,
    prattEarlySeriesTerm z σ q*(∑' i,if I ≤ i then prattEarlyRetainedLongSuffixDyad Good q i else 0)
  refine ⟨C_A+C_E+C_R+C_M+C_L+C_T,?_⟩
  intro N
  have h0 := pratt_early_series_term_nonneg z σ hz.le
  let S := (Finset.range N).filter Nat.Prime
  let J := Finset.range N
  let Bdy := fun i=>((Finset.Ioc ((2:ℕ)^i) (2*(2:ℕ)^i)).filter (fun s=>s.Prime ∧ ¬Good s))
  let Head := fun i=>prattSparsePrimeDyad ((2:ℕ)^i)
  let Lens := fun i=>Finset.Icc 1 ⌊(prattEarlyDyadLog i)^(1/32:ℝ)⌋₊
  let LTest := fun (q m : ℕ)=>(m*q+1).Prime ∧ (Real.log (q:ℝ))^(3/4:ℝ)≤Real.log (m:ℝ)
  let TailTest := fun (q i : ℕ)=>I ≤ i ∧ Real.log (q:ℝ)≤3*(prattEarlyDyadLog i)^(4/3:ℝ)-2*prattEarlyDyadLog i
  let Fq (q i : ℕ) := if I ≤ i then prattEarlyRetainedLongSuffixDyad Good q i else 0
  have A_bound :
      (∑ t∈(prattEarlyTruncatedWords N).filter
        (fun t=>Real.log (t.1:ℝ)≤K*(1+(t.2.length:ℝ))^44),
          prattEarlyWeight σ t.1*z^t.2.length)≤C_A := by
    have hSet : (prattEarlyTruncatedWords N).filter
        (fun t=>Real.log (t.1:ℝ)≤K*(1+(t.2.length:ℝ))^44)=S.sigma A := by
      ext t
      simp only [prattEarlyTruncatedWords,Finset.mem_filter,Finset.mem_sigma,A,S]
      tauto
    rw [hSet,Finset.sum_sigma]
    simp only [←Finset.mul_sum,S,Finset.sum_filter]
    exact hA.sum_le_tsum J (fun p _=>by
      split
      · exact mul_nonneg (pratt_early_weight_nonneg' _ _) (Finset.sum_nonneg (fun _ _=>pow_nonneg hz.le _))
      · rfl)
  have E_bound : (∑ i∈J,∑ q∈Head i,prattEarlyWeight σ q)≤C_E :=
    hE.sum_le_tsum J (fun i _=>Finset.sum_nonneg (fun _ _=>pratt_early_weight_nonneg' _ _))
  have R_bound : (∑ i∈J,prattEarlyRetainedRootDyad Good σ i)≤C_R :=
    hR.sum_le_tsum J (fun i _=>Finset.sum_nonneg (fun _ _=>Finset.sum_nonneg
      (fun _ _=>Finset.sum_nonneg (fun _ _=>pratt_early_weight_nonneg' _ _))))
  have M_sum (s : ℕ) (hs : s.Prime) :
      (∑ a∈prattEarlyChainWords s s,∑ j∈Finset.Icc 1 ⌊(Real.log (s:ℝ))^(1/32:ℝ)⌋₊,
        ∑ v∈prattEarlySparseSuffixWords (Real.log (s:ℝ)) j s,
          prattEarlyWeight σ (readPrimePath s v)*z^a.length)=prattEarlyMarkedShortCost z σ s := by
    have he (a : List ℕ) (j : ℕ) (v : List ℕ) :
        prattEarlyWeight σ (readPrimePath s v)*z^a.length=
        (prattEarlyWeight σ s*z^a.length)*prattEarlyWeightRatio σ s (readPrimePath s v) := by
      rw [pratt_early_product_weight_ratio σ s _ hs]
      ring
    calc
      _ = ∑ a∈prattEarlyChainWords s s, (prattEarlyWeight σ s*z^a.length)*
          (∑ j∈Finset.Icc 1 ⌊(Real.log (s:ℝ))^(1/32:ℝ)⌋₊,
            ∑ v∈prattEarlySparseSuffixWords (Real.log (s:ℝ)) j s,
              prattEarlyWeightRatio σ s (readPrimePath s v)) := by
        apply Finset.sum_congr rfl
        intro a ha
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j hj
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun v _=>he a j v)
      _ = _ := pratt_early_word_prefix_sum_mul z σ s hs _
  have M_bound :
      (∑ i∈J,∑ s∈Bdy i,∑ a∈prattEarlyChainWords s s,
        ∑ j∈Finset.Icc 1 ⌊(Real.log (s:ℝ))^(1/32:ℝ)⌋₊,
        ∑ v∈prattEarlySparseSuffixWords (Real.log (s:ℝ)) j s,
          prattEarlyWeight σ (readPrimePath s v)*z^a.length)≤C_M := by
    calc
      _ = ∑ i∈J,∑ s∈Bdy i,prattEarlyMarkedShortCost z σ s := by
        apply Finset.sum_congr rfl
        intro i hi
        exact Finset.sum_congr rfl (fun s hs=>M_sum s (Finset.mem_filter.mp hs).2.1)
      _ ≤ _ := hM.sum_le_tsum J (fun _ _=>Finset.sum_nonneg
        (fun _ _=>pratt_early_marked_short_cost_nonneg _ _ hz.le _))
  have L_sum (q : ℕ) (hq : q.Prime) :
      (∑ a∈prattEarlyChainWords q q,∑ m∈J.filter (LTest q),
        prattEarlyWeight σ (m*q+1)*z^a.length*z)=
      z*(prattEarlySeriesTerm z σ q*(∑ m∈J,prattEarlyActualLongTerm σ q m)) := by
    have he (a : List ℕ) (m : ℕ) :
        prattEarlyWeight σ (m*q+1)*z^a.length*z=
        (prattEarlyWeight σ q*z^a.length)*(z*prattEarlyWeightRatio σ q (m*q+1)) := by
      rw [pratt_early_product_weight_ratio σ q _ hq]
      ring
    simp only [he,←Finset.mul_sum]
    rw [pratt_early_word_prefix_sum_mul z σ q hq,Finset.sum_filter]
    change prattEarlySeriesTerm z σ q*(z*(∑ m∈J,prattEarlyActualLongTerm σ q m))=
      z*(prattEarlySeriesTerm z σ q*(∑ m∈J,prattEarlyActualLongTerm σ q m))
    ring
  have L_bound :
      (∑ q∈S,∑ a∈prattEarlyChainWords q q,∑ m∈J.filter (LTest q),
        prattEarlyWeight σ (m*q+1)*z^a.length*z)≤
      C_L+(z*(1/σ+ε))*(∑ q∈J,prattEarlySeriesTerm z σ q) := by
    have hL1 := pratt_early_actual_long_good_finite_charge z σ ε hz.le hσ hε Glong S (fun _=>J) hGL
    have hL2 := pratt_early_actual_long_bad_finite_charge z σ hz.le hσ Glong S (fun _=>J) hBL
    have H (q : ℕ) (hq : q∈S) :
        prattEarlySeriesTerm z σ q*∑ m∈J,prattEarlyActualLongTerm σ q m=
        (if Glong q then prattEarlySeriesTerm z σ q*∑ m∈J,prattEarlyActualLongTerm σ q m else 0)+
        (if q.Prime ∧ ¬Glong q then prattEarlySeriesTerm z σ q*∑ m∈J,prattEarlyActualLongTerm σ q m else 0) := by
      have hp := (Finset.mem_filter.mp hq).2
      by_cases h : Glong q <;> simp [h,hp]
    rw [Finset.sum_congr rfl (fun q hq=>L_sum q (Finset.mem_filter.mp hq).2),←Finset.mul_sum,
      Finset.sum_congr rfl H,Finset.sum_add_distrib]
    have hSJ := Finset.sum_le_sum_of_subset_of_nonneg (show S⊆J from Finset.filter_subset _ _) (fun q _ _=>h0 q)
    have hPos : 0≤1/σ+ε := add_nonneg (div_nonneg zero_le_one hσ.le) hε.le
    have hF := mul_le_mul_of_nonneg_left
      (add_le_add (hL1.trans (mul_le_mul_of_nonneg_left hSJ hPos)) hL2) hz.le
    exact hF.trans_eq (by dsimp [C_L]; ring)
  have T_sum (q : ℕ) (hq : q.Prime) :
      (∑ a∈prattEarlyChainWords q q,∑ i∈J.filter (TailTest q),
        ∑ j∈Lens i,∑ x∈prattEarlyAffinePrimeRoots ((2:ℕ)^i) q 1,
        ∑ v∈prattEarlyRetainedFamily Good ((2:ℕ)^i) q 1 j (prattEarlyDyadLog i) x,
          prattEarlyWeight σ q*z^a.length*z*((q:ℝ)/(readPrimePath (((2:ℕ)^i+1+x)*q+1) v:ℝ)))=
      z*(prattEarlySeriesTerm z σ q*(∑ i∈J,Fq q i)) := by
    have he (a : List ℕ) (i x : ℕ) (v : List ℕ) :
        prattEarlyWeight σ q*z^a.length*z*((q:ℝ)/(readPrimePath (((2:ℕ)^i+1+x)*q+1) v:ℝ))=
        (prattEarlyWeight σ q*z^a.length)*(z*((q:ℝ)/(readPrimePath (q*((2:ℕ)^i+1+x)+1) v:ℝ))) := by
      rw [mul_comm ((2:ℕ)^i+1+x) q]
      ring
    simp only [he,←Finset.mul_sum]
    rw [pratt_early_word_prefix_sum_mul z σ q hq _,Finset.sum_filter]
    have H (i : ℕ) : (if TailTest q i then
        ∑ j∈Lens i,∑ x∈prattEarlyAffinePrimeRoots ((2:ℕ)^i) q 1,
        ∑ v∈prattEarlyRetainedFamily Good ((2:ℕ)^i) q 1 j (prattEarlyDyadLog i) x,
          (q:ℝ)/(readPrimePath (q*((2:ℕ)^i+1+x)+1) v:ℝ) else 0)=Fq q i := by
      dsimp only [Fq,TailTest,prattEarlyRetainedLongSuffixDyad]
      change _ = (if I ≤ i then if Real.log (q:ℝ)≤3*(prattEarlyDyadLog i)^(4/3:ℝ)-2*prattEarlyDyadLog i
        then _ else 0 else 0)
      by_cases hI : I ≤ i <;> by_cases hW : Real.log (q:ℝ)≤3*(prattEarlyDyadLog i)^(4/3:ℝ)-2*prattEarlyDyadLog i
        <;> simp only [hI,hW, and_true,and_false,false_and,if_true,if_false] <;> rfl
    rw [Finset.sum_congr rfl (fun i _=>H i)]
    ring
  have T_bound :
      (∑ q∈S,∑ a∈prattEarlyChainWords q q,∑ i∈J.filter (TailTest q),
        ∑ j∈Lens i,∑ x∈prattEarlyAffinePrimeRoots ((2:ℕ)^i) q 1,
        ∑ v∈prattEarlyRetainedFamily Good ((2:ℕ)^i) q 1 j (prattEarlyDyadLog i) x,
          prattEarlyWeight σ q*z^a.length*z*((q:ℝ)/(readPrimePath (((2:ℕ)^i+1+x)*q+1) v:ℝ)))≤
      C_T+(z*ε)*(∑ q∈J,prattEarlySeriesTerm z σ q) := by
    have hF0 (q i : ℕ) : 0≤Fq q i := by
      dsimp only [Fq]; split
      · exact pratt_early_retained_long_suffix_dyad_nonneg _ _ _
      · exact le_rfl
    rw [Finset.sum_congr rfl (fun q hq=>T_sum q (Finset.mem_filter.mp hq).2),←Finset.mul_sum]
    let U := (Finset.range Q₀).filter Nat.Prime
    have HU (q : ℕ) (hq : q∈S) :
        prattEarlySeriesTerm z σ q*(∑ i∈J,Fq q i)≤
        (if q∈U then prattEarlySeriesTerm z σ q*(∑' i,Fq q i) else 0)+
        ε*prattEarlySeriesTerm z σ q := by
      have hp := (Finset.mem_filter.mp hq).2
      have hS := hRet q hp
      have hCmp := hS.sum_le_tsum J (fun i _=>hF0 q i)
      by_cases hu : q∈U
      · rw [if_pos hu]
        exact (mul_le_mul_of_nonneg_left hCmp (h0 q)).trans
          (le_add_of_nonneg_right (mul_nonneg hε.le (h0 _)))
      · rw [if_neg hu,zero_add,mul_comm ε]
        have hQ : Q₀≤q := by
          apply Nat.le_of_not_gt
          intro hh
          exact hu (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hh,hp⟩)
        exact mul_le_mul_of_nonneg_left (hCmp.trans (hQ₀ q hQ hp)) (h0 _)
    have H := Finset.sum_le_sum HU
    rw [Finset.sum_add_distrib,←Finset.mul_sum,←Finset.sum_filter] at H
    have H_U : (∑ q∈S.filter (fun q=>q∈U),prattEarlySeriesTerm z σ q*(∑' i,Fq q i))≤
        ∑ q∈U,prattEarlySeriesTerm z σ q*(∑' i,Fq q i) :=
      Finset.sum_le_sum_of_subset_of_nonneg (fun q hq=>(Finset.mem_filter.mp hq).2)
        (fun q _ _=>mul_nonneg (h0 _) (tsum_nonneg (hF0 q)))
    have hSJ := Finset.sum_le_sum_of_subset_of_nonneg (show S⊆J from Finset.filter_subset _ _) (fun q _ _=>h0 q)
    exact (mul_le_mul_of_nonneg_left (H.trans (add_le_add H_U
      (mul_le_mul_of_nonneg_left hSJ hε.le))) hz.le).trans_eq (by dsimp [C_T,U,Fq]; ring)
  simp only [prattEarlyCodes,Finset.sum_disj_sum,Finset.sum_sigma,prattEarlyCodePay]
  change _ ≤ C_A+C_E+C_R+C_M+C_L+C_T+(z*(1/σ+ε)+z*ε)*
    (∑ q∈J,prattEarlySeriesTerm z σ q)
  have HB := add_le_add A_bound (add_le_add E_bound (add_le_add R_bound
    (add_le_add M_bound (add_le_add L_bound T_bound))))
  exact HB.trans_eq (by ring)

#print axioms pratt_early_code_budgets
end
end Pratt
