import Suite.FranklV22ThreeCopyKLGroup
import Suite.FranklV22ThreeCopyMaxRepair

namespace FranklV22ThreeCopyPinsker
open Finset Real FranklV22ThreeCopyKLGroup FranklV22ThreeCopyBinaryPinsker
open FranklV22ThreeCopyMaxRepair FranklV10MaskedKLDefect FranklV10MaskedConstants
noncomputable section
variable {A : Type*} [Fintype A] [DecidableEq A]

theorem bernKL_terms {u s : ℝ} (hu : 0≤u) (hu1 : u≤1) (hs : 0<s) (hs1 : s<1) :
    bernKL s u=term u s+term (1-u) (1-s) := by
  rw [term_log hu hs,term_log (sub_nonneg.mpr hu1) (sub_pos.mpr hs1)]
  unfold bernKL bitEntropy FranklV10Coupling.entropyTerm
  ring

/-- Actual finite Pinsker inequality for the overlap disagreement mass of
maximal coupling; reference law is positive on its finite alphabet. -/
theorem finite_pinsker (p q : A→ℝ) (hp : ∀ i,0≤p i) (hq : ∀ i,0<q i)
    (hm : ∑ i,p i=1) (hn : ∑ i,q i=1) :
    2*(loss p q)^2≤∑ i,term (p i) (q i) := by
  classical
  let S := univ.filter fun i => q i<p i
  let T := univ \ S
  have hSplit (f : A→ℝ) : (∑ i∈S,f i)+(∑ i∈T,f i)=∑ i,f i := by
    rw [add_comm]
    exact sum_sdiff (subset_univ S)
  have he : loss p q=(∑ i∈S,p i)-(∑ i∈S,q i) := by
    rw [←excess_sum p q hm]
    have hh : (∑ i,excess p q i)=∑ i∈S,excess p q i := by
      symm
      apply sum_subset (subset_univ S)
      intro i _ hi
      have h : p i≤q i := le_of_not_gt (fun h => hi (mem_filter.mpr ⟨mem_univ _,h⟩))
      simp [excess,overlap,min_eq_left h]
    rw [hh,←sum_sub_distrib]
    apply sum_congr rfl
    intro i hi
    simp [excess,overlap,min_eq_right (mem_filter.mp hi).2.le]
  by_cases hS : S.Nonempty
  · have hT : T.Nonempty := by
      by_contra hn'
      have hEmpty := not_nonempty_iff_eq_empty.mp hn'
      have hUp : ∀ i, i∈S := by
        intro i
        by_contra h
        have : i∈T := mem_sdiff.mpr ⟨mem_univ _,h⟩
        simpa [hEmpty] using this
      have hh : (∑ i,q i)<∑ i,p i :=
        sum_lt_sum (fun i _ => (mem_filter.mp (hUp i)).2.le)
          (let ⟨i,hi⟩ := hS; ⟨i,mem_univ _,(mem_filter.mp hi).2⟩)
      rw [hm,hn] at hh
      exact (lt_irrefl _) hh
    let Q := ∑ i∈S,q i
    let P := ∑ i∈S,p i
    have hQ : 0<Q := sum_pos (fun i _ => hq i) hS
    have hQc : 0<∑ i∈T,q i := sum_pos (fun i _ => hq i) hT
    have hQs : Q+(∑ i∈T,q i)=1 := (hSplit q).trans hn
    have hPs : P+(∑ i∈T,p i)=1 := (hSplit p).trans hm
    have hQ1 : Q<1 := by linarith only [hQs,hQc]
    have hP : 0≤P := sum_nonneg (fun i _ => hp i)
    have hPc : 0≤∑ i∈T,p i := sum_nonneg (fun i _ => hp i)
    have hP1 : P≤1 := by linarith only [hPs,hPc]
    have hA := kl_group S p q (fun i _ => hp i) (fun i _ => hq i) hQ
    have hB := kl_group T p q (fun i _ => hp i) (fun i _ => hq i) hQc
    have hQ' : ∑ i∈T,q i=1-Q := by linarith only [hQs]
    have hP' : ∑ i∈T,p i=1-P := by linarith only [hPs]
    rw [hQ',hP'] at hB
    rw [he]
    calc
      _ ≤ bernKL Q P := binary_pinsker hQ hQ1 hP hP1
      _ = term P Q+term (1-P) (1-Q) := bernKL_terms hP hP1 hQ hQ1
      _ ≤ _ := (add_le_add hA hB).trans_eq (hSplit _)
  · have hEmpty := not_nonempty_iff_eq_empty.mp hS
    rw [he,hEmpty,sum_empty,sum_empty,sub_self,zero_pow (by decide : (2:ℕ)≠0),mul_zero]
    have hh := kl_group univ p q (fun i _ => hp i) (fun i _ => hq i)
      (show 0<∑ i,q i by rw [hn]; exact zero_lt_one)
    simpa [hm,hn,term] using hh

end
end FranklV22ThreeCopyPinsker
#print axioms FranklV22ThreeCopyPinsker.finite_pinsker
