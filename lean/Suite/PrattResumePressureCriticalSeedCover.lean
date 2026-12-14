import Suite.PrattResumePressureCriticalDyadSuffix
import Suite.PrattResumePressureCriticalConcreteBlock

namespace Pratt
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 2000000

def prattCriticalCappedSuffix (X : ℕ) (V : ℝ) (j r : ℕ) : Finset (List ℕ) := by
  classical
  exact (prattFixedWords (Finset.Icc 2 X) j).filter
    (fun w=>cutoffPrimeWord 2 r w ∧ w.length=j ∧ ∀ m∈w,Real.log (m:ℝ)≤V)

theorem pratt_critical_capped_suffix_mem {X j r p : ℕ} {V : ℝ} {w : List ℕ}
    (hr : 2<r) (W : cutoffPrimeWord 2 r w) (hEnd : readPrimePath r w=p)
    (hX : p≤X) (hV : Real.log (p:ℝ)≤V) (hL : w.length=j) :
    w∈prattCriticalCappedSuffix X V j r := by
  classical
  have hM : ∀ m∈w,2≤m := QuantitativePratt.source_all_positive_prime_word_gt_two r hr w W.1
    (fun i hi=>(W.2 i hi).2)
  have hi (m : ℕ) (hm : m∈w) : m≤p := by
    have E := pratt_prime_word_prod_lower r w
    rw [hEnd] at E
    exact (pratt_word_multiplier_le_prod w hM m hm).trans
      ((Nat.le_mul_of_pos_left _ (by omega : 0<r)).trans E)
  refine Finset.mem_filter.mpr ⟨?_,W,hL,fun m hm=>?_⟩
  · rw [←hL]
    exact pratt_fixed_words_mem _ w (fun m hm=>Finset.mem_Icc.mpr ⟨hM m hm,(hi m hm).trans hX⟩)
  · exact (Real.log_le_log
      (by exact_mod_cast (by have := hM m hm; omega : 0<m))
      (by exact_mod_cast hi m hm)).trans hV

def prattCriticalCandidateTopUnion (D : Finset ℕ) (j k X : ℕ) (V : ℝ) : Finset ℕ :=
  D.biUnion (fun Q=>prattCriticalBoundedContinuedSet
    (prattGrowingTerminals Q (prattCriticalGrowingWords Q j))
    (prattCriticalCappedSuffix X V) k)

/-- Exact finite covering of the source seed mass by selected true
short-growth blocks and their genuine suffixes. Only scalar choice
of the window and coverage by sufficiently large dyads remain as
hypotheses; no sieve or continuation estimate enters the covering. -/
theorem pratt_critical_seed_set_subset_growing_top
    (A b : ℝ) (hb : 0<b) (hA : 0<A) (h k j N : ℕ) (hk : 0<k) (hN : 0<N)
    (hFit : k+N*j≤h)
    (hBudget : A*Real.log (h:ℝ)-Real.log (b*(k:ℝ))≤(N:ℝ)*Real.log (3/2:ℝ))
    (hHeight : ∀ r : ℕ, r.Prime → k≤height r → b*(height r:ℝ)≤Real.log (r:ℝ))
    (D : Finset ℕ)
    (hDyad : ∀ s : ℕ, s.Prime → s≤prattCriticalSeedCutoff A h →
      b*(k:ℝ)≤Real.log (s:ℝ) → ∃ Q∈D,2≤Q ∧ Q<s ∧ s≤2*Q) :
    prattCriticalSeedSet A h⊆prattCriticalCandidateTopUnion D j (h-k)
      (prattCriticalSeedCutoff A h) ((h:ℝ)^A) := by
  classical
  intro p hp
  obtain ⟨hpX,hpP,hph⟩ := Finset.mem_filter.mp hp
  have pX := (Finset.mem_Icc.mp hpX).2
  have pR : (p:ℝ)≤Real.exp ((h:ℝ)^A) :=
    (show (p:ℝ)≤(prattCriticalSeedCutoff A h:ℝ) by exact_mod_cast pX).trans
      (Nat.floor_le (Real.exp_pos _).le)
  have pV : Real.log (p:ℝ)≤(h:ℝ)^A := by
    have E := Real.log_le_log (by exact_mod_cast hpP.pos) pR
    simpa only [Real.log_exp] using E
  obtain ⟨q,w,W,hEnd,hLen,i,hi,s,r,v,hs,hr,Wv,hJ,hev,hsH,hsP,hrP,hsLow,hrGrow,hCap⟩ :=
    pratt_critical_actual_growing_middle_block hpP hph hFit hN b A hb hk hA hHeight pV hBudget
  have hIdx₁ : k+i*j≤w.length := by
    rw [hLen]
    exact (Nat.add_le_add_left (Nat.mul_le_mul_right j (by omega : i≤N)) k).trans hFit
  have hsX : s≤prattCriticalSeedCutoff A h := by
    rw [hs]
    have E : readPrimePath q (w.take (k+i*j))≤readPrimePath q w := by
      simpa only [List.take_length] using pratt_read_prefix_monotone W hIdx₁
    exact E.trans (hEnd.symm ▸ pX)
  obtain ⟨Q,hQD,hQ2,hQs,hsQ⟩ := hDyad s hsP hsX hsLow
  let P := prattGrowingTerminals Q (prattCriticalGrowingWords Q j)
  have rMem : r∈P := pratt_critical_actual_block_mem_dyadic_terminals Wv hJ hev hQ2 hQs hsQ
    (hCap Q hQ2 hQs hsQ)
  have hr2 : 2<r := by
    have E := pratt_prime_word_prod_lower s v
    rw [hev] at E
    have hP := pratt_word_product_positive v
      (QuantitativePratt.source_all_positive_prime_word_gt_two s (by omega) v Wv.1
        (fun l hl=>(Wv.2 l hl).2))
    have hR := (Nat.le_mul_of_pos_right s hP).trans E
    omega
  let e := k+(i+1)*j
  have he : e≤w.length := by
    rw [hLen]
    exact (Nat.add_le_add_left (Nat.mul_le_mul_right j (by omega : i+1≤N)) k).trans hFit
  have Wt := cutoffPrimeWord_suffix W e he
  rw [←hr] at Wt
  have hR : readPrimePath r (w.drop e)=p := by rw [hr,←readPrimePath_append,List.take_append_drop,hEnd]
  have hL : (w.drop e).length≤h-k := by
    rw [List.length_drop,hLen]
    dsimp [e]
    omega
  refine Finset.mem_biUnion.mpr ⟨Q,hQD,Finset.mem_biUnion.mpr
    ⟨(w.drop e).length,Finset.mem_range.mpr (Nat.lt_succ_of_le hL),
      Finset.mem_biUnion.mpr ⟨r,rMem,Finset.mem_image.mpr ⟨w.drop e,?_,hR⟩⟩⟩⟩
  exact pratt_critical_capped_suffix_mem hr2 Wt hR pX pV rfl

#print axioms pratt_critical_seed_set_subset_growing_top
end
end Pratt


