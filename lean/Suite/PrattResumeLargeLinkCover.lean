import Suite.PrattResumeLargeLinkGrid
import Suite.PrattV14DyadicPrimeMass

namespace Pratt
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 1000000

/-- Literal dyadic covering for all actual large successors. The original
    threshold is m>(log q)^b, not an assumed multiplier index restriction. -/
theorem pratt_large_cover (q σ : ℕ) (T : Finset ℕ) (L b : ℝ)
    (hL : 0<L) (hU : 1≤Real.log L) (hQ : L≤Real.log (q:ℝ))
    (hb : 30<b)
    (hT : ∀ m∈T, 3≤m ∧ (m*q+1).Prime ∧ (Real.log (q:ℝ))^b<(m:ℝ)) :
    ∃ S : Finset ℕ,
      (∀ i∈S, b*Real.log L/2≤((i+1:ℕ):ℝ)*Real.log 2) ∧
      (∑ m∈T,prattLogWeight σ (m*q+1)/prattLogWeight σ q)≤
        ∑ i∈S,prattWeightedDyad σ q (2^(i+1)) := by
  classical
  let f (m : ℕ) := (m-1).log2-1
  let S := T.image f
  let w (m : ℕ) := prattLogWeight σ (m*q+1)/prattLogWeight σ q
  let a := Real.log 2
  let u := Real.log (q:ℝ)
  have ha1 : a≤1 := by
    have H := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
    unfold a
    linarith
  have hu : 0<u := hL.trans_le hQ
  have hLogU : Real.log L≤Real.log u := Real.log_le_log hL hQ
  have hDy (m : ℕ) (hm : m∈T) : 2^(f m+1)<m ∧ m≤2*(2^(f m+1)) := by
    have hm3 := (hT m hm).1
    have hmN : m-1≠0 := by omega
    have hm2 : 2≤m-1 := by omega
    have hd : 1≤(m-1).log2 := (Nat.le_log2 hmN).mpr (by simpa using hm2)
    have hF : f m+1=(m-1).log2 := by unfold f; omega
    rw [hF]
    have hD := Nat.log2_self_le hmN
    have hD' : m-1<2^((m-1).log2+1) := Nat.lt_log2_self
    rw [pow_succ,mul_comm] at hD'
    omega
  refine ⟨S,?_,?_⟩
  · intro i hi
    obtain ⟨m,hm,rfl⟩ := Finset.mem_image.mp hi
    have Hdy := (hDy m hm).2
    have Hlog := Real.log_lt_log (Real.rpow_pos_of_pos hu _) (hT m hm).2.2
    rw [Real.log_rpow hu] at Hlog
    have hMr : (0:ℝ)<m := by exact_mod_cast (show 0<m by have := (hT m hm).1; omega)
    have H := Real.log_le_log hMr (show (m:ℝ)≤((2*(2^(f m+1)):ℕ):ℝ) by exact_mod_cast Hdy)
    rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Real.log_mul (by norm_num) (by positivity),Real.log_pow] at H
    have H' := mul_le_mul_of_nonneg_right hLogU (show 0≤b by linarith)
    have H'' := mul_le_mul_of_nonneg_left hU (show 0≤b by linarith)
    change b*Real.log L/2≤((f m+1:ℕ):ℝ)*Real.log 2
    change Real.log 2≤1 at ha1
    nlinarith only [Hlog,H,H',H'',ha1,hb]
  · let G (i : ℕ) := T.filter (fun m => f m=i)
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
    change (∑ m∈T,w m)≤_
    rw [←hCov,Finset.sum_biUnion hDis]
    apply Finset.sum_le_sum
    intro i hi
    unfold prattWeightedDyad
    have Hsub : G i⊆(Finset.Ioc (2^(i+1)) (2*2^(i+1))).filter (fun m=>(m*q+1).Prime) := by
      intro m hm
      obtain ⟨ht,he⟩ := Finset.mem_filter.mp hm
      have HD := hDy m ht
      rw [he] at HD
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr HD,(hT m ht).2.1⟩
    exact Finset.sum_le_sum_of_subset_of_nonneg Hsub (fun m _ _=>by unfold w prattLogWeight; positivity)

#print axioms pratt_large_cover
end
end Pratt
