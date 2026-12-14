import Suite.PrattResumeRankinHarmonic
import Suite.PrattResumeActualRouteWords
import Suite.PrattResumeFKLWalkWords

namespace Pratt
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 1800000

def prattFKLChainWeight (s : ℝ) (w : List ℕ) : ℝ :=
  (w.map (fun m : ℕ=>(m:ℝ)^(-s))).prod

/-- Uniform treatment of starts below the fixed cutoff.  The fuel
    counts how many increasing small labels can remain, but the crossing
    multiplier itself ranges over all finite subsets of the convergent
    Dirichlet row, not just a finite set of successors. -/
theorem pratt_fkl_small_start_extension (s A : ℝ) (hs : 1<s) (hA : 0<A) (y : ℕ)
    (Large : ∀ q : ℕ, q.Prime → y<q → ∀ E : Finset (List ℕ),
      (∀ w∈E,(∀ m∈w,2≤m) ∧ ∀ i ≤ w.length,(readPrimePath q (w.take i)).Prime) →
      ∑ w∈E,prattFKLChainWeight s w≤A) :
    ∃ B : ℝ,0<B ∧ ∀ q : ℕ, q.Prime → ∀ E : Finset (List ℕ),
      (∀ w∈E,(∀ m∈w,2≤m) ∧ ∀ i ≤ w.length,(readPrimePath q (w.take i)).Prime) →
      ∑ w∈E,prattFKLChainWeight s w≤B := by
  classical
  let K := 1+1/(s-1)
  let B₀ := max A 1
  have hK : 1≤K := by
    unfold K
    have H : 0<1/(s-1) := one_div_pos.mpr (by linarith)
    linarith only [H]
  have hB₀ : 1≤B₀ := le_max_right _ _
  have hW0 (w : List ℕ) : 0≤prattFKLChainWeight s w := fkl_word_weight_nonneg _ (fun m=>Real.rpow_nonneg (by positivity : 0≤(m:ℝ)) _) _
  have H (n q : ℕ) (hq : q.Prime) (hy : y<q+n) (E : Finset (List ℕ))
      (hE : ∀ w∈E,(∀ m∈w,2≤m) ∧ ∀ i ≤ w.length,(readPrimePath q (w.take i)).Prime) :
      ∑ w∈E,prattFKLChainWeight s w≤B₀*K^n := by
    induction n generalizing q E with
    | zero =>
      exact (Large q hq (by simpa using hy) E hE).trans (by simpa only [pow_zero,mul_one] using (le_max_left A (1:ℝ)))
    | succ n ih =>
      let E₁ := E.filter (fun w=>w≠[])
      let head (w : List ℕ) := w.head?.getD 0
      let M := E₁.image head
      let T (m : ℕ) := (E₁.filter (fun w=>head w=m)).image List.tail
      have hHead (m : ℕ) (hm : m∈M) : 2≤m := by
        obtain ⟨w,hw,rfl⟩:=Finset.mem_image.mp hm
        obtain ⟨hwE,hwN⟩:=Finset.mem_filter.mp hw
        cases w with
        | nil => contradiction
        | cons a w => exact (hE _ hwE).1 a (by simp)
      have hRows (m : ℕ) (hm : m∈M) :
          (∑ w∈E₁.filter (fun w=>head w=m),prattFKLChainWeight s w)≤
          (m:ℝ)^(-s)*(B₀*K^n) := by
        let F := E₁.filter (fun w=>head w=m)
        have hDecomp (w : List ℕ) (hw : w∈F) : m::w.tail=w := by
          obtain ⟨hw₁,hw₂⟩:=Finset.mem_filter.mp hw
          cases w with
          | nil => exact ((Finset.mem_filter.mp hw₁).2 rfl).elim
          | cons a w =>
            have E : a=m := hw₂
            subst a
            rfl
        have hTail (u : List ℕ) (hu : u∈T m) :
            (∀ j∈u,2≤j) ∧ ∀ i ≤ u.length,(readPrimePath (m*q+1) (u.take i)).Prime := by
          obtain ⟨w,hw,HE⟩:=Finset.mem_image.mp hu
          have HD : m::u=w := by rw [←HE]; exact hDecomp _ hw
          have hWE : w∈E := (Finset.mem_filter.mp (Finset.mem_filter.mp hw).1).1
          have H := hE w hWE
          rw [←HD] at H
          exact ⟨fun j hj=>H.1 _ (List.mem_cons_of_mem _ hj),fun i hi=>H.2 (i+1) (by simp only [List.length_cons]; omega)⟩
        have hR : (m*q+1).Prime := by
          obtain ⟨w,hw,HE⟩:=Finset.mem_image.mp hm
          have HF : w∈F := Finset.mem_filter.mpr ⟨hw,HE⟩
          have H := hE w (Finset.mem_filter.mp hw).1
          rw [←hDecomp w HF] at H
          exact H.2 1 (by simp)
        have hInc : q<m*q+1 := by
          have HQ := Nat.mul_le_mul_right q (show 1≤m from (by decide : 1≤2).trans (hHead m hm))
          rw [Nat.one_mul] at HQ
          omega
        have hI := ih (m*q+1) hR (by omega) (T m) hTail
        have hInject : ∀ a∈F,∀ b∈F,List.tail a=List.tail b→a=b := by
          intro a ha b hb H
          exact (hDecomp a ha).symm.trans ((congrArg (List.cons m) H).trans (hDecomp b hb))
        have hSum : (∑ w∈F,prattFKLChainWeight s w) =
            (m:ℝ)^(-s)*(∑ u∈T m,prattFKLChainWeight s u) := by
          change _=(m:ℝ)^(-s)*(∑ u∈F.image List.tail,prattFKLChainWeight s u)
          rw [Finset.sum_image hInject,Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro w hw
          conv_lhs => rw [←hDecomp w hw]
          rfl
        rw [hSum]
        exact mul_le_mul_of_nonneg_left hI (by positivity)
      have hE₀ : ∑ w∈E.filter (fun w=>w=[]),prattFKLChainWeight s w≤1 := by
        refine (Finset.sum_le_sum_of_subset_of_nonneg (show E.filter (fun w=>w=[])⊆{[]} from ?_)
          (fun w _ _=>hW0 w)).trans (by simp [prattFKLChainWeight])
        intro w hw
        exact Finset.mem_singleton.mpr (Finset.mem_filter.mp hw).2
      have hM : ∑ m∈M,(m:ℝ)^(-s)≤1/(s-1) := by
        have H := pratt_rankin_harmonic_finite (s-1) (by linarith) M hHead
        simpa only [show -s=-(1+(s-1)) by ring] using H
      have hBₙ : 1≤B₀*K^n := by
        simpa only [one_mul] using mul_le_mul hB₀ (one_le_pow₀ hK) (by norm_num) (zero_le_one.trans hB₀)
      calc
        _ = (∑ w∈E.filter (fun w=>w=[]),prattFKLChainWeight s w) +
            (∑ w∈E₁,prattFKLChainWeight s w) :=
          (Finset.sum_filter_add_sum_filter_not E (fun w=>w=[]) _).symm
        _ ≤ 1+∑ w∈E₁,prattFKLChainWeight s w := add_le_add_right hE₀ _
        _ = 1+∑ m∈M,∑ w∈E₁.filter (fun w=>head w=m),prattFKLChainWeight s w := by
          rw [Finset.sum_fiberwise_of_maps_to (show ∀ w∈E₁,head w∈M from fun w hw=>Finset.mem_image_of_mem _ hw)]
        _ ≤ 1+∑ m∈M,(m:ℝ)^(-s)*(B₀*K^n) := add_le_add_left (Finset.sum_le_sum hRows) _
        _ = 1+(∑ m∈M,(m:ℝ)^(-s))*(B₀*K^n) := by rw [Finset.sum_mul]
        _ ≤ 1+(1/(s-1))*(B₀*K^n) :=
          add_le_add_left (mul_le_mul_of_nonneg_right hM (by positivity)) _
        _ ≤ (B₀*K^n)+(1/(s-1))*(B₀*K^n) := add_le_add_right hBₙ _
        _ = _ := by rw [pow_succ]; unfold K; ring
  exact ⟨B₀*K^(y+1),by positivity,fun q hq E hE=>H (y+1) q hq (by omega) E hE⟩

#print axioms pratt_fkl_small_start_extension
end
end Pratt
