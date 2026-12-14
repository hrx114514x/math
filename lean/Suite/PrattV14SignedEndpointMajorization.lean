import Suite.PrattV14SignedPrimitiveReindex

namespace Pratt
open scoped BigOperators ComplexConjugate
noncomputable section
set_option maxHeartbeats 950000

theorem weighted_complex_endpoint_majorant {A : Type*} [Fintype A]
    (g v : A→ℂ) (keep : A→Prop) [DecidablePred keep] (N E : ℝ)
    (hN : 0≤N) (h : ∀ a,‖v a-(if keep a then (N:ℂ) else 0)‖≤E) :
    ‖∑ a,g a*v a‖ ≤
      N*(∑ a : {a // keep a},‖g a.val‖)+E*(∑ a,‖g a‖) := by
  classical
  have HB (a : A) : ‖v a‖≤ (if keep a then N else 0)+E := by
    let z : ℂ := if keep a then (N:ℂ) else 0
    have H := norm_add_le z (v a-z)
    have HE : z+(v a-z)=v a := by ring
    rw [HE] at H
    have HZ : ‖z‖=(if keep a then N else 0) := by
      unfold z
      split <;> simp [abs_of_nonneg hN]
    exact H.trans (add_le_add (le_of_eq HZ) (h a))
  have HS :
      (∑ a,‖g a‖*(if keep a then N else 0)) = N*∑ a : {a // keep a},‖g a.val‖ := by
    rw [Finset.mul_sum]
    have H := Finset.sum_subtype (p:=keep) (F:=Subtype.fintype keep)
      ((Finset.univ : Finset A).filter keep) (fun _=>by simp) (fun a=>N*‖g a‖)
    rw [← H,Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro a _
    split <;> simp_all [mul_comm]
  calc
    _ ≤ ∑ a,‖g a*v a‖ := norm_sum_le _ _
    _ ≤ ∑ a,‖g a‖*((if keep a then N else 0)+E) := by
      apply Finset.sum_le_sum
      intro a _
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (HB a) (norm_nonneg _)
    _ = _ := by simp_rw [mul_add,Finset.sum_add_distrib,HS,← Finset.sum_mul]; ring

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def signedActualPhase (D : ℕ) (hD : Squarefree D) (r : ι→ℕ) (hr : ∀ i,r i∣D)
    [∀ i,NeZero (r i)] (sign : ι→Bool) (a : RawPrimitiveFrequency r) (q : ℕ) : ℂ :=
  ∏ i,let z := ZMod.stdAddChar (a.val i *
    squarefreeNegInvPerm (r i) (hD.squarefree_of_dvd (hr i)) (q:ZMod (r i)))
  if sign i then conj z else z

/-- The exact per-denominator-tuple signed high-moment phase bound:
    actual primitive congruence main term plus actual period error. -/
theorem actual_signed_tuple_endpoint_bound (D q N : ℕ) (hD : Squarefree D) [NeZero D]
    (r : ι→ℕ) (hr : ∀ i,r i∣D) [∀ i,NeZero (r i)] (sign : ι→Bool)
    [Fintype (RawPrimitiveFrequency r)]
    [Fintype (ActualPrimitiveFrequencySolution D r)]
    (S : Finset ℕ) (c : ι→ℂ) (g : RawPrimitiveFrequency r→ℂ)
    (hG : ∀ a,‖g a‖=∏ i,‖c i‖*actualMomentFourier D hD r hr S i (a.val i)) :
    ‖∑ a : RawPrimitiveFrequency r,
      g a*(∑ j∈Finset.range N,signedActualPhase D hD r hr sign a (q+j))‖ ≤
      (N:ℝ)*(∑ a : ActualPrimitiveFrequencySolution D r,
        ∏ i,‖c i‖*actualMomentFourier D hD r hr S i (a.val.val i)) +
      (D:ℝ)*(∑ a : RawPrimitiveFrequency r,‖g a‖) := by
  classical
  let keep (a : RawPrimitiveFrequency r) : Prop :=
    D∣∑ i,(actualFrequencySignFlip r sign a.val i).val*(D/r i)
  have H₀ := weighted_complex_endpoint_majorant g
    (fun a=>∑ j∈Finset.range N,signedActualPhase D hD r hr sign a (q+j))
    keep (N:ℝ) (D:ℝ) (by positivity) (fun a=>by
      simpa only [signedActualPhase,keep,Complex.ofReal_natCast] using
        actual_signed_frequency_interval D q N hD r hr sign a.val)
  letI signedInst : Fintype (ActualSignedPrimitiveFrequency D r sign) := Subtype.fintype keep
  have Hmain :
      (∑ a : {a // keep a},‖g a.val‖) =
      ∑ a : ActualPrimitiveFrequencySolution D r,
        ∏ i,‖c i‖*actualMomentFourier D hD r hr S i (a.val.val i) := by
    change (∑ a : ActualSignedPrimitiveFrequency D r sign,‖g a.val‖) = _
    simp_rw [hG]
    exact actualSignedPrimitive_abs_reindex D hD r hr sign S c
  rw [Hmain] at H₀
  exact H₀

#print axioms weighted_complex_endpoint_majorant
#print axioms actual_signed_tuple_endpoint_bound
end
end Pratt
