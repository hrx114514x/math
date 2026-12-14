import Suite.PrattV40QuantitativeActualFixedPivotCrossBudget
import Suite.PrattV40QuantitativeActualFixedPivotSameBudget
import Suite.PrattV40QuantitativeActualMultiRetainedMarkGate
import Suite.PrattV40QuantitativeActualRetainedParentRecipLoad
import Suite.PrattV40QuantitativeSourceMultiCutoff

namespace QuantitativePratt
open Filter Classical
open scoped BigOperators ENNReal
noncomputable section

set_option maxHeartbeats 1000000 in
/-- A true retained before observation with a small sum of marked cross-pair masses. -/
theorem actual_multi_retained_choose_sparse_before (eta : ℝ) (hη : eta < 1/100) :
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
      let R := Q.biUnion (sourceRetainedParentGroups A)
      let W := (Finset.range J).image (fun a=>s+a+1)
      let F := R.product W
      let B := sourceIsParentMarkedPair hP b (M c)
      let d (i j : P×ℕ) := sourceFiniteJointMass (G c) (ρ c) (C c i.2) (C c j.2)
        i.1.val j.1.val (normalizedFKLState b i.1) (normalizedFKLState b j.1)
      2≤J → (J:ℝ)/n≤1/589824 →
      ∃ (p : P) (D : Finset (P×ℕ)), p∈R ∧ (p,s+1)∈F ∧ D⊆F ∧
        (1:ℝ)/p.val≤1/48 ∧ 1/384≤(∑ i∈D,(1:ℝ)/i.1.val) ∧
        (∀ i ∈ D, i.1 ≠ p ∧ s + 1 < i.2 ∧ i.2 ≤ m) ∧
        (∑ j∈D,if B p j.1 then d (p,s+1) j else 0) ≤ 1/6144 := by
  have hR := tendsto_natCast_atTop_atTop (R:=ℝ)
  filter_upwards [actual_fixed_pivot_cross_prime_budget eta hη,
    hR.eventually (actual_fixed_pivot_same_prime_budget eta hη),
    source_multi_actual_interval_budgets,eventually_ge_atTop (48:ℕ),
    hR.eventually (Real.tendsto_log_atTop.eventually (eventually_ge_atTop (4:ℝ))),
    hR.eventually actual_multi_literal_clock_block_length] with n hCross hSame hGr hn48 hv4 hClock
  have hn4 : 4≤n := by omega
  intro P L hLP hP hL h2 hLdef μ hμ hμ' m b Q hn k s J T c G ρ C hpT U M hQ hT hKQ hFit A R W F B d hJ2 hSmall
  let S := sourceRetainedParentGroups A
  letI hz : ∀ p : P, NeZero p.val := fun p => ⟨(hP _ p.property).ne_zero⟩
  let X := sourceParentPivotDigit hP b
  let mark (i j : P×ℕ) := (X i.1,X j.1) ∈ sourcePairMarkDigits (G c)
    i.1.val j.1.val (ρ c) (C c i.2) (C c j.2)
  let nk := (1000:ℕ)^(k-1)*n
  have hnk : 1 ≤ nk := Nat.succ_le_of_lt (Nat.mul_pos (pow_pos (by decide) _) hn)
  have hTop := (hClock μ hμ hμ').1
  have hN : (nk:ℝ) = (1000:ℝ)^(k-1)*n := by dsimp [nk]; push_cast; rfl
  rw [← hN] at hTop
  obtain ⟨hk,hK,hJ⟩ := source_multi_group_and_time_cutoffs n μ hn4 hμ hμ'
  have hJ' : (W.card:ℝ) ≤ 2*Real.log n := by
    dsimp only [W]
    rw [Finset.card_image_of_injective _ (fun _ _ e => by omega),Finset.card_range]
    exact hJ
  have hR (p : P) (hp : p ∈ R) : p.val ∈ T := by
    obtain ⟨i,hi,hp⟩ := Finset.mem_biUnion.mp hp
    exact source_retained_member_in_global A hi hp
  have hn1 : (1:ℝ) < n := by exact_mod_cast (show 1<n by omega)
  have hSel (p : P) (hp : p ∈ R) : p.val ∉ L ∧ (n:ℝ) ≤ p.val ∧ p.val ≤ 2*nk := by
    obtain ⟨hpr,hlo,hhi⟩ := source_target_union_primes n k p.val (hR p hp)
    have HH : (n:ℝ) ≤ p.val := by exact_mod_cast hlo
    refine ⟨?_,HH,hhi⟩
    rw [hLdef]
    exact source_target_prime_outside_low n hn1 P p.val HH
  have hw (j : ℕ) (hj : j ∈ W) : s ≤ j ∧ j ≤ m := by
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hj
    have Ha := Finset.mem_range.mp ha
    omega
  have hSameB := hSame P L hLP hP hL h2 m b R W nk s hnk hTop hSel hw hJ'
  have hCrossB := hCross P L hLP hP hL h2 m b k s J Q hQ hT hn hFit hTop hJ hK A
  have Hclock := source_multi_short_clock (Real.log n) μ hv4 hμ hμ'
  have hLoad := source_actual_retained_parent_reciprocal_load A J s (by linarith)
    hKQ Hclock.1 Hclock.2.1 (fun i hi => ⟨(hGr μ hμ hμ' i (Finset.mem_range.mp (hQ hi))).1,
      (hGr μ hμ hμ' i (Finset.mem_range.mp (hQ hi))).2.1⟩)
  let u := fun q : P=>(1:ℝ)/q.val
  have hpU (q : P) (hq : q∈R) : u q≤(1:ℝ)/n :=
    one_div_le_one_div_of_le (by exact_mod_cast hn) (hSel q hq).2.1
  have hWcard : W.card=J := by
    unfold W
    rw [Finset.card_image_of_injective _ (fun _ _ e=>by omega),Finset.card_range]
  have hProd (A : Finset P) (V : Finset ℕ) :
      (∑ i∈A.product V,u i.1)=(V.card:ℝ)*(∑ q∈A,u q) := by
    calc
      _ = ∑ q∈A,∑ _∈V,u q := Finset.sum_product' A V (fun q _=>u q)
      _ = _ := by simp only [Finset.sum_const,nsmul_eq_mul,Finset.mul_sum]
  have hLoad' : 1/96≤(J:ℝ)*(∑ q∈R,u q) := by
    have H := hLoad.1
    change 1/96≤∑ i∈R.product W,u i.1 at H
    rwa [hProd,hWcard] at H
  have hcard : (6144:ℝ)≤R.card := by
    have H : (∑ q∈R,u q)≤(R.card:ℝ)*(1/n) := by
      calc
        _ ≤ ∑ q∈R,(1:ℝ)/n := Finset.sum_le_sum hpU
        _ = _ := by simp [nsmul_eq_mul]
    have H' := mul_le_mul_of_nonneg_left H (show (0:ℝ)≤J by positivity)
    have H'' := mul_le_mul_of_nonneg_left hSmall (show (0:ℝ)≤R.card by positivity)
    have HH : (J:ℝ)*((R.card:ℝ)*(1/n))=(R.card:ℝ)*((J:ℝ)/n) := by ring
    rw [HH] at H'
    linarith only [hLoad',H',H'']
  have hW₀ : s+1∈W := Finset.mem_image.mpr ⟨0,Finset.mem_range.mpr (by omega),by simp⟩
  let E := R.image (fun q=>(q,s+1))
  let e := fun (i : P×ℕ) => ∑ j∈F,if B i.1 j.1 then d i j else 0
  have he0 (i : P×ℕ) (j : P×ℕ) : 0≤(if B i.1 j.1 then d i j else 0) := by
    split
    · exact sourceFiniteJointMass_nonneg _ _ (fun _ _=>ENNReal.toReal_nonneg) _ _ _ _ _ _
    · exact le_rfl
  have hEF : E⊆F := by
    intro i hi
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hi
    exact Finset.mem_product.mpr ⟨hp,hW₀⟩
  have hRows : (∑ q∈R,e (q,s+1))≤1 := by
    rw [←Finset.sum_image (fun p _ q _ eq=>congrArg Prod.fst eq)]
    exact (Finset.sum_le_sum_of_subset_of_nonneg hEF (fun i _ _=>Finset.sum_nonneg (fun j _=>he0 i j))).trans hCrossB
  have hp : ∃ p∈R,e (p,s+1)≤1/6144 := by
    by_cases hh : ∃ p∈R,e (p,s+1)≤1/6144
    · exact hh
    exfalso
    have h (q : P) (hq : q∈R) : 1/6144<e (q,s+1) :=
      lt_of_not_ge (fun h'=>hh ⟨q,hq,h'⟩)
    have hne : R.Nonempty := Finset.card_pos.mp (by exact_mod_cast
      (show (0:ℝ)<R.card by linarith))
    obtain ⟨a,ha⟩ := hne
    have H : (∑ _∈R,(1:ℝ)/6144)<∑ p∈R,e (p,s+1) :=
      Finset.sum_lt_sum (fun q hq=>(h q hq).le) ⟨a,ha,h a ha⟩
    simp only [Finset.sum_const,nsmul_eq_mul] at H
    linarith only [hcard,hRows,H]
  obtain ⟨p,hp,hpE⟩ := hp
  let W' := W.erase (s+1)
  let D := (R.erase p).product W'
  have hW' : W'.card=J-1 := by unfold W'; rw [Finset.card_erase_of_mem hW₀,hWcard]
  have hHalf : (J:ℝ)≤2*(W'.card:ℝ) := by rw [hW']; exact_mod_cast (show J≤2*(J-1) by omega)
  have hWle : W'.card≤J := hW'.trans_le (Nat.sub_le _ _)
  have hD : D⊆F := by
    intro a ha
    obtain ⟨x,y⟩ := Finset.mem_product.mp ha
    exact Finset.mem_product.mpr ⟨Finset.mem_of_mem_erase x,Finset.mem_of_mem_erase y⟩
  have hV : 1/384≤∑ i∈D,u i.1 := by
    have hTot0 : 0≤∑ q∈R,u q := Finset.sum_nonneg (fun q _=>by unfold u; positivity)
    have A := mul_le_mul_of_nonneg_right hHalf hTot0
    have hEr : (∑ q∈R.erase p,u q)+u p=∑ q∈R,u q := Finset.sum_erase_add _ _ hp
    have hh : (W'.card:ℝ)*u p ≤ 1/589824 := by
      calc
        _ ≤ (J:ℝ)*(1/n) := mul_le_mul (by exact_mod_cast hWle) (hpU p hp)
          (by unfold u; positivity) (by positivity)
        _ = (J:ℝ)/n := by ring
        _ ≤ _ := hSmall
    have hEr' := congrArg (fun x : ℝ=>(W'.card:ℝ)*x) hEr
    dsimp only at hEr'
    rw [mul_add] at hEr'
    change 1/384≤∑ i∈(R.erase p).product W',u i.1
    rw [hProd]
    linarith only [hLoad',A,hh,hEr']
  have hUL : u p≤1/48 := (hpU p hp).trans
    (one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hn48))
  refine ⟨p,D,hp,Finset.mem_product.mpr ⟨hp,hW₀⟩,hD,hUL,hV,?_,?_⟩
  · intro a ha
    obtain ⟨ha',hb⟩ := Finset.mem_product.mp ha
    obtain ⟨v,hv,he⟩ := Finset.mem_image.mp (Finset.mem_of_mem_erase hb : a.2∈W)
    have H := Finset.mem_range.mp hv
    have Hne := (Finset.mem_erase.mp hb).1
    exact ⟨(Finset.mem_erase.mp ha').1,by omega,by omega⟩
  · exact (Finset.sum_le_sum_of_subset_of_nonneg hD (fun j _ _=>he0 (p,s+1) j)).trans hpE

#print axioms actual_multi_retained_choose_sparse_before
end
end QuantitativePratt
