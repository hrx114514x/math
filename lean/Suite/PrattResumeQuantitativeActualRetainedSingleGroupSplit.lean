import Suite.PrattV40QuantitativeActualMarkTableCoverage
import Suite.PrattV40QuantitativeActualMultiCountableContinuation
import Suite.PrattV40QuantitativeRetainedParentMarkFacts

namespace QuantitativePratt
open Classical
open scoped BigOperators ENNReal
noncomputable section

private theorem actual_clock_product_load {P : Finset ℕ} (R : Finset P) (T : Finset ℕ) :
    (∑ a∈R.product T,(1:ℝ)/a.1.val) = (T.card:ℝ)*(∑ p∈R,(1:ℝ)/p.val) := by
  calc
    _ = ∑ p∈R,∑ _∈T,(1:ℝ)/p.val := Finset.sum_product' R T (fun (p : P) (_ : ℕ)=>(1:ℝ)/p.val)
    _ = _ := by simp only [Finset.sum_const,nsmul_eq_mul,Finset.mul_sum]

/-- One actual retained group admits a nonempty before clock and later
tests at distinct primes. The load assumption is precisely the load of
this group, not a claim that every group has a fixed load when k grows. -/
theorem actual_multi_retained_single_group_split {P L : Finset ℕ}
    (hLP : L ⊆ P) (hP : ∀ p∈P,p.Prime) (hL : ∀ p∈L,p.Prime) (h2 : 2∈L)
    (n : ℕ) (hn : 24≤n) (eta : ℝ) (m : ℕ) (b : Pratt.PrattFKLState P)
    (k s J : ℕ) (hJ : 2≤J) (hremove : (J:ℝ)/n ≤ 1/384) (hClock : s+J≤m)
    (Q : Finset ℕ) (hQ : Q ⊆ Finset.range k)
    (hT : ∀ i < k,sourceTargetPrimeInterval n i ⊆ P)
    (h0 : 0<n) :
    let T := sourceTargetPrimeUnion n k
    let c := restrictFKLState hLP b
    let G := fun c => sourceMultiVirtualFinset hL h2 m c n eta s
    let ρ := fun c (t : SmoothHistory L hL m c)=> (smoothHistoryWeight hL m c t).toReal
    let C := fun c j => sourceActualSolidOffset hL m c j
    let hpT := fun p hp => (source_target_union_primes n k p hp).1
    let U := fun c => sourceFullSingleClockMarks T hpT (G c) (ρ c) (fun a=>C c (s+a+1)) J
    let M := fun c => sourceFullPairClockMarks T hpT (G c) (ρ c) (fun a=>C c (s+a+1)) J
    ∀ (A : SourceParentRetainedAtPivot hP hLP n k h0 Q hQ hT b U M) (g : ℕ), g∈Q →
    let R := sourceRetainedParentGroups A g
    let W := (Finset.range J).image (fun j=>s+j+1)
    let X := sourceParentPivotDigit hP b
    letI hz : ∀ p : P,NeZero p.val := fun p=>⟨(hP _ p.property).ne_zero⟩
    1/96 ≤ (∑ a∈R.product W,(1:ℝ)/a.1.val) →
    ∃ (p : P) (D : Finset (P×ℕ)),
      p∈R ∧ (p,s+1)∈R.product W ∧ D⊆R.product W ∧
      (1:ℝ)/p.val≤1/24 ∧ 1/384≤(∑ a∈D,(1:ℝ)/a.1.val) ∧
      (∀ a∈D,a.1≠p ∧ s+1<a.2 ∧ a.2≤m) ∧
      X p ∉ sourceSingleMarkDigits (G c) p.val (ρ c) (C c (s+1)) ∧
      (∀ a∈D,X a.1 ∉ sourceSingleMarkDigits (G c) a.1.val (ρ c) (C c a.2)) ∧
      (∀ a∈D,(X p,X a.1) ∉
         sourcePairMarkDigits (G c) p.val a.1.val (ρ c) (C c (s+1)) (C c a.2)) := by
  intro T c G ρ C hpT U M A g hg R W X hload
  have hR : R.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty.mp h] at hload
    norm_num at hload
  obtain ⟨p,hp⟩ := hR
  let W' := W.erase (s+1)
  let D := (R.erase p).product W'
  have hw₀ : s+1∈W := Finset.mem_image.mpr ⟨0,Finset.mem_range.mpr (by omega),by simp⟩
  have hWcard : W.card=J := by
    unfold W
    rw [Finset.card_image_of_injective _ (fun _ _ h=>by omega),Finset.card_range]
  have hW' : W'.card=J-1 := by rw [show W' = W.erase (s+1) from rfl,Finset.card_erase_of_mem hw₀,hWcard]
  have hpN : n≤p.val := (source_target_union_primes n k p.val
    (source_retained_member_in_global A hg hp)).2.1
  have hpN' : (n:ℝ)≤p.val := by exact_mod_cast hpN
  have hn' : (0:ℝ)<n := by exact_mod_cast h0
  have hpU : (1:ℝ)/p.val≤1/n := one_div_le_one_div_of_le hn' hpN'
  have h24 : (1:ℝ)/n≤1/24 :=
    one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hn)
  have hsub : D⊆R.product W := by
    intro a ha
    obtain ⟨ha,hb⟩ := Finset.mem_product.mp ha
    exact Finset.mem_product.mpr ⟨Finset.mem_of_mem_erase ha,Finset.mem_of_mem_erase hb⟩
  let S := ∑ q∈R,(1:ℝ)/q.val
  let S' := ∑ q∈R.erase p,(1:ℝ)/q.val
  have hS : 0≤S := Finset.sum_nonneg (fun q _=>by positivity)
  have hErase : S'+1/(p.val:ℝ)=S := Finset.sum_erase_add _ _ hp
  have hJr : (J:ℝ)=((J-1:ℕ):ℝ)+1 := by exact_mod_cast (show J=J-1+1 by omega)
  have hTwice : (J:ℝ)≤2*(W'.card:ℝ) := by rw [hW']; exact_mod_cast (show J≤2*(J-1) by omega)
  have hCard : (W'.card:ℝ)≤J := by rw [hW']; exact_mod_cast Nat.sub_le J 1
  have hload' : (1:ℝ)/96≤(J:ℝ)*S := by
    rw [actual_clock_product_load,hWcard] at hload
    exact hload
  have hLeft : (1:ℝ)/192≤(W'.card:ℝ)*S := by
    have E := mul_le_mul_of_nonneg_right hTwice hS
    nlinarith only [hload',E]
  have hLoss : (W'.card:ℝ)*(1/(p.val:ℝ))≤1/384 := by
    calc
      _ ≤ (J:ℝ)*(1/n) := mul_le_mul hCard hpU (by positivity) (by positivity)
      _ ≤ _ := by rw [mul_one_div]; exact hremove
  have hDload : (1:ℝ)/384≤∑ a∈D,(1:ℝ)/a.1.val := by
    rw [show D=(R.erase p).product W' from rfl,actual_clock_product_load]
    change _≤(W'.card:ℝ)*S'
    have E := congrArg (fun w : ℝ=>(W'.card:ℝ)*w) hErase
    nlinarith only [hLeft,hLoss,E]
  refine ⟨p,D,hp,Finset.mem_product.mpr ⟨hp,hw₀⟩,hsub,hpU.trans h24,hDload,?_,?_,?_,?_⟩
  · intro a ha
    obtain ⟨hq,hj⟩ := Finset.mem_product.mp ha
    obtain ⟨m',hm',hmEQ⟩ := Finset.mem_image.mp (Finset.mem_of_mem_erase hj : a.2∈W)
    have H := Finset.mem_range.mp hm'
    have hne := (Finset.mem_erase.mp hj).1
    exact ⟨(Finset.mem_erase.mp hq).1,by omega,by omega⟩
  · exact source_full_single_marks_avoid_time (G c) (ρ c) (C c) hP hpT b p
      (source_retained_member_in_global A hg hp) s J (s+1) hw₀
      (source_retained_parent_single_unmarked A g hg p hp)
  · intro a ha
    obtain ⟨hq,hj⟩ := Finset.mem_product.mp ha
    have hq' := Finset.mem_of_mem_erase hq
    exact source_full_single_marks_avoid_time (G c) (ρ c) (C c) hP hpT b a.1
      (source_retained_member_in_global A hg hq') s J a.2 (Finset.mem_of_mem_erase hj)
      (source_retained_parent_single_unmarked A g hg a.1 hq')
  · intro a ha hmark
    obtain ⟨hq,hj⟩ := Finset.mem_product.mp ha
    have hq' := Finset.mem_of_mem_erase hq
    have hpw := source_retained_member_in_global A hg hp
    have hqw := source_retained_member_in_global A hg hq'
    have hne : p≠a.1 := Ne.symm (Finset.mem_erase.mp hq).1
    have hbad := source_full_pair_marks_cover_time (G c) (ρ c) (C c) hP hpT b
      p a.1 hpw hqw hne s J (s+1) a.2 hw₀ (Finset.mem_of_mem_erase hj) hmark
    rcases lt_trichotomy p.val a.1.val with h | h | h
    · exact source_retained_parent_internal_unmarked A g hg p a.1 hp hq' h hbad
    · exact hne (Subtype.ext h)
    · have hs := sourceActualParentMarkedPair_symm (G c) (ρ c) (fun a=>C c (s+a+1)) J hP hpT b p a.1
      exact source_retained_parent_internal_unmarked A g hg a.1 p hq' hp h (hs.mp hbad)

#print axioms actual_multi_retained_single_group_split
end
end QuantitativePratt
