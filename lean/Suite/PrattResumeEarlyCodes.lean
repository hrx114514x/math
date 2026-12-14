import Suite.PrattResumeEarlyWordCoding
import Suite.PrattResumeEarlyFiniteRenewal

namespace Pratt
open Set Classical
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 4500000

theorem pratt_early_actual_word_length_le_terminal {q p : ℕ} {u : List ℕ}
    (h : PrattEarlyActualWord q p u) : q+u.length≤p := by
  induction h with
  | empty q => simp
  | @cons q p m u hq hr hm hT ih =>
    have h := Nat.le_mul_of_pos_left q hm
    simp only [List.length_cons]
    omega

theorem pratt_early_short_to_actual {q p : ℕ} {u : List ℕ}
    (h : PrattEarlyShortWord q p u) : PrattEarlyActualWord q p u := by
  induction h with
  | empty q => exact PrattEarlyActualWord.empty q
  | cons qP rP hm hS hT ih => exact PrattEarlyActualWord.cons qP rP hm ih

/-- A native forward split has an exact decoding: the code need not store
the lower start prime, since the selected prefix's backward word stores
everything necessary to recover the original backward enumeration. -/
theorem pratt_early_actual_word_split_decode {q r p : ℕ} {pre tail v : List ℕ}
    (hPre : PrattEarlyActualWord q r pre) (hR : r.Prime)
    (hTail : PrattEarlyActualWord r p tail)
    (hV : v=prattEarlyBacktrace q (pre++tail)) :
    prattEarlyBacktrace q pre ∈ prattEarlyChainWords r r ∧
    readPrimePath r tail=p ∧
    v=prattEarlyBacktrace r tail++prattEarlyBacktrace q pre ∧
    v.length=(prattEarlyBacktrace q pre).length+tail.length := by
  refine ⟨pratt_early_backtrace_mem hPre hR r
    (by have := pratt_early_actual_word_length_le_terminal hPre; omega),
    pratt_early_actual_word_read hTail,?_,?_⟩
  · rw [hV,pratt_early_backtrace_append,pratt_early_actual_word_read hPre]
  · simp only [hV,pratt_early_backtrace_length,List.length_append]

/-- The tilted reference series equals the finite sum of actual objects,
with terminal prime carried as the sigma index. -/
def prattEarlyTruncatedWords (N : ℕ) : Finset (Σ _ : ℕ,List ℕ) :=
  ((Finset.range N).filter Nat.Prime).sigma (fun p=>prattEarlyChainWords p p)

theorem pratt_early_truncated_words_eq (z σ : ℝ) (N : ℕ) :
    (∑ x∈prattEarlyTruncatedWords N,prattEarlyWeight σ x.1*z^x.2.length)=
      ∑ p∈Finset.range N,prattEarlySeriesTerm z σ p := by
  rw [prattEarlyTruncatedWords,Finset.sum_sigma]
  simp only [←Finset.mul_sum,←pratt_full_mass_eq_weighted_words,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro p hp
  by_cases hP : p.Prime <;> simp [prattEarlySeriesTerm,prattEarlyWeight,hP,div_eq_mul_inv,mul_comm]

/-- Arrays of codes preserve duplicate terminal labels. Mapping each code
back to both the terminal and full backward word gives the exact finite
nonnegative bound, without assuming distinct terminal primes. -/
theorem pratt_early_truncated_cover_bound {ι : Type*} [DecidableEq ι]
    [Nonempty ι] (z σ : ℝ) (hz : 0≤z) (N : ℕ)
    (A : Finset ι) (decode : ι→(Σ _ : ℕ,List ℕ)) (pay : ι→ℝ)
    (h0 : ∀ c∈A,0≤pay c)
    (hCover : ∀ x∈prattEarlyTruncatedWords N,∃ c∈A,
      decode c=x ∧ prattEarlyWeight σ x.1*z^x.2.length≤pay c) :
    (∑ p∈Finset.range N,prattEarlySeriesTerm z σ p)≤∑ c∈A,pay c := by
  rw [←pratt_early_truncated_words_eq]
  let T := prattEarlyTruncatedWords N
  have hW (x : (Σ _ : ℕ,List ℕ)) : ∃ c, x∈T →
      c∈A ∧ decode c=x ∧ prattEarlyWeight σ x.1*z^x.2.length≤pay c := by
    by_cases hx : x∈T
    · obtain ⟨c,hc,hE,hC⟩ := hCover x hx
      exact ⟨c,fun _=>⟨hc,hE,hC⟩⟩
    · exact ⟨Classical.choice inferInstance,fun H=>(hx H).elim⟩
  choose f hf using hW
  have hF : Set.InjOn f T := by
    intro x hx y hy h
    exact ((hf x hx).2.1).symm.trans ((congrArg decode h).trans (hf y hy).2.1)
  calc
    _ ≤ ∑ x∈T,pay (f x) := Finset.sum_le_sum (fun x hx=>(hf x hx).2.2)
    _ = ∑ c∈T.image f,pay c := (Finset.sum_image hF).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg
      (fun c hc=>by obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hc; exact (hf x hx).1)
      (fun c hc _=>h0 c hc)

#print axioms pratt_early_actual_word_split_decode
#print axioms pratt_early_truncated_cover_bound
end
end Pratt
