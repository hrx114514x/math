import Suite.PrattResumeEarlyNearGridBudget
import Suite.PrattResumeEarlyFarTail
import Suite.PrattResumeHarmonicBudget

namespace Pratt
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 4000000


def prattSparseUnweightedDyad (q M : ℕ) : ℝ :=
  ∑ m∈(Finset.Ioc M (2*M)).filter (fun m=>(m*q+1).Prime),1/(m:ℝ)

theorem pratt_sparse_unweighted_dyad_reciprocal_bound (q M : ℕ) (hM : 2≤M) :
    prattSparseUnweightedDyad q M≤(dyadicPrimeSuccessorCount M q:ℝ)/(M:ℝ) := by
  classical
  let S := (Finset.Ioc M (2*M)).filter (fun m=>(m*q+1).Prime)
  have h : ((S.card:ℕ):ℤ)=dyadicPrimeSuccessorCount M q := by
    simp [S,dyadicPrimeSuccessorCount,Finset.sum_boole]
  have hR : (S.card:ℝ)=(dyadicPrimeSuccessorCount M q:ℝ) := by exact_mod_cast h
  have hp : 0<(M:ℝ) := by exact_mod_cast (show 0<M by omega)
  change (∑ m∈S,1/(m:ℝ))≤_
  rw [←hR]
  calc
    _≤∑ _m∈S,1/(M:ℝ) := by
      apply Finset.sum_le_sum
      intro m hm
      apply one_div_le_one_div_of_le hp
      exact_mod_cast (Finset.mem_Ioc.mp (Finset.mem_filter.mp hm).1).1.le
    _=_ := by simp only [Finset.sum_const,nsmul_eq_mul,div_eq_mul_inv,one_mul]

theorem pratt_sparse_unweighted_bounded_reciprocal
    (q : ℕ) (hq : q.Prime) (Y : ℝ) (hY : 0<Y)
    (T : Finset ℕ) (hT : ∀ m∈T,3≤m∧(m*q+1).Prime∧Real.log m≤Y) :
    (∑ m∈T,1/(m:ℝ))≤
      (250000*Real.exp 2)/Real.log 2*(1+Real.log (max 1 (Y/Real.log 2))) := by
  classical
  let f (m : ℕ) := (m-1).log2-1
  let S := T.image f
  let w (m : ℕ) := 1/(m:ℝ)
  let l := Real.log 2
  let N := ⌊Y/l⌋₊
  let C := 250000*Real.exp 2
  have hl : 0<l := Real.log_pos (by norm_num)
  have hC : 0<C := by positivity
  have hDy (m : ℕ) (hm : m∈T) : 2^(f m+1)<m ∧ m≤2*(2^(f m+1)) := by
    have hM3 := (hT m hm).1
    have hmN : m-1≠0 := by omega
    have hm2 : 2≤m-1 := by omega
    have hd : 1≤(m-1).log2 := (Nat.le_log2 hmN).mpr (by simpa using hm2)
    have hF : f m+1=(m-1).log2 := by unfold f; omega
    rw [hF]
    have hD := Nat.log2_self_le hmN
    have hD' : m-1<2^((m-1).log2+1) := Nat.lt_log2_self
    rw [pow_succ,mul_comm] at hD'
    omega
  have hLog (i : ℕ) : Real.log (((2:ℕ)^(i+1):ℕ):ℝ)=((i+1:ℕ):ℝ)*l := by
    rw [Nat.cast_pow,Nat.cast_ofNat,Real.log_pow]
  have hCover : (∑ m∈T,w m)≤∑ i∈S,prattSparseUnweightedDyad q (2^(i+1)) := by
    let G (i : ℕ) := T.filter (fun m => f m=i)
    have hCov : S.biUnion G=T := by
      ext m
      simp only [Finset.mem_biUnion,S,Finset.mem_image,G,Finset.mem_filter]
      constructor
      · rintro ⟨i,hi,hm,he⟩
        exact hm
      · intro hm
        exact ⟨f m,⟨m,hm,rfl⟩,hm,rfl⟩
    have hDis : Set.PairwiseDisjoint (↑S) G := by
      intro i _ j _ hij
      apply Finset.disjoint_left.mpr
      intro m hi hj
      exact hij (((Finset.mem_filter.mp hi).2).symm.trans (Finset.mem_filter.mp hj).2)
    rw [←hCov,Finset.sum_biUnion hDis]
    apply Finset.sum_le_sum
    intro i hi
    unfold prattSparseUnweightedDyad
    have Hsub : G i⊆(Finset.Ioc (2^(i+1)) (2*2^(i+1))).filter (fun m=>(m*q+1).Prime) := by
      intro m hm
      obtain ⟨ht,he⟩ := Finset.mem_filter.mp hm
      have HD := hDy m ht
      rw [he] at HD
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr HD,(hT m ht).2.1⟩
    apply Finset.sum_le_sum_of_subset_of_nonneg Hsub
    intro m hm _
    unfold w
    positivity
  have hSub : S.image (fun i : ℕ=>i+1)⊆Finset.Icc 1 N := by
    intro j hj
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hj
    obtain ⟨m,hm,rfl⟩ := Finset.mem_image.mp hi
    have H := (Real.log_le_log (show (0:ℝ)<((2:ℕ)^(f m+1):ℕ) by positivity)
      (show (((2:ℕ)^(f m+1):ℕ):ℝ)≤(m:ℝ) by exact_mod_cast (hDy m hm).1.le)).trans (hT m hm).2.2
    rw [hLog] at H
    exact Finset.mem_Icc.mpr ⟨Nat.succ_pos _,
      (Nat.le_floor_iff (div_nonneg hY.le hl.le)).mpr ((le_div_iff₀ hl).mpr H)⟩
  apply hCover.trans
  calc
    _ ≤ ∑ i∈S,(C/l)*(1/((i+1:ℕ):ℝ)) := by
      apply Finset.sum_le_sum
      intro i hi
      let M : ℕ := 2^(i+1)
      have hM : 2≤M := by
        simpa only [pow_one] using Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (show 1 ≤ i+1 by omega)
      have hM0 : (0:ℝ)<M := by exact_mod_cast (show 0<M by omega)
      apply (pratt_sparse_unweighted_dyad_reciprocal_bound q M hM).trans
      apply (div_le_iff₀ hM0).mpr
      apply (pratt_pointwise_successor_dyad M q hM hq).trans_eq
      rw [show Real.log (M:ℝ)=((i+1:ℕ):ℝ)*l from hLog i]
      ring
    _ = ∑ j∈S.image (fun i : ℕ=>i+1),(C/l)*(1/(j:ℝ)) := by
      rw [Finset.sum_image (fun _ _ _ _ h=>Nat.succ.inj h)]
    _ ≤ ∑ j∈Finset.Icc 1 N,(C/l)*(1/(j:ℝ)) :=
      Finset.sum_le_sum_of_subset_of_nonneg hSub (fun _ _ _=>by positivity)
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      by_cases hN : N=0
      · simp [hN]
        have hLog0 := Real.log_nonneg (le_max_left (1:ℝ) (Y/l))
        linarith
      · have hN0 := Nat.pos_of_ne_zero hN
        have hNR : (0:ℝ)<N := by exact_mod_cast hN0
        have hNZ : (N:ℝ)≤max 1 (Y/l) := (Nat.floor_le (by positivity : 0≤Y/l)).trans (le_max_right _ _)
        exact (pratt_harmonic_upper N hN0).trans (add_le_add_left (Real.log_le_log hNR hNZ) _)

#print axioms pratt_sparse_unweighted_bounded_reciprocal
end
end Pratt
