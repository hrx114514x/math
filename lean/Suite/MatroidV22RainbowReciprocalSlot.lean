import Suite.MatroidV10SparseReciprocal

namespace MatroidBounds
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 0
variable {V : Type} [DecidableEq V]

/-- The rainbow/early-sparse strengthened reciprocal charge: the
complementary family uses only d-1 slots and misses no anchored line. -/
theorem sparse_rainbow_reciprocal_slot_bound (C : Finset V) (a f : V → ℝ)
    (d l M : ℝ)
    (hd : 1<d) (hl : 0<l) (hM : 0<M)
    (ha : ∀ v∈C,0<a v) (hf : ∀ v∈C,0≤f v)
    (hCap : ∀ v∈C,a v+f v≤1)
    (hA : ∑ v ∈ C,a v=d*l)
    (hF : ∑ v ∈ C,f v≤(d-1)*M)
    (hSlack : ∑ v ∈ C,a v*(1-f v)≤l*(d-M)) :
    l+M≤d-l/(d-1) := by
  let t (v : V) := 1-f v
  have ht (v : V) (hv : v∈C) : 0<t v := by have h := ha v hv; have hh := hCap v hv; dsimp [t]; linarith
  have hC : C.Nonempty := by
    apply Finset.card_pos.mp
    by_contra! h
    have he : C=∅ := Finset.card_eq_zero.mp (by omega)
    have hx : (0:ℝ)=d*l := by simpa [he] using hA
    exact (ne_of_gt (mul_pos (by linarith : 0<d) hl)) hx.symm
  let H := ∑ v ∈ C,a v/t v
  let T := ∑ v ∈ C,a v*t v
  have hT : 0<T := Finset.sum_pos (fun v hv => mul_pos (ha v hv) (ht v hv)) hC
  have hH : 0≤H := Finset.sum_nonneg (fun v hv => div_nonneg (ha v hv).le (ht v hv).le)
  have hCauchy := weighted_reciprocal_cauchy C a t hC ha ht
  rw [hA] at hCauchy
  change (d*l)^2≤T*H at hCauchy
  have hS : T≤l*(d-M) := hSlack
  have hDen : 0<d-M := by
    apply lt_of_mul_lt_mul_left _ hl.le
    simpa using hT.trans_le hS
  have hPer (v : V) (hv : v∈C) : a v/t v≤a v+f v := by
    apply (div_le_iff₀ (ht v hv)).mpr
    have h0 := hf v hv
    have h := mul_le_mul_of_nonneg_right (hCap v hv) h0
    dsimp [t]
    nlinarith only [h]
  have hUpper : H≤d*l+(d-1)*M := by
    have h := Finset.sum_le_sum (s := C) hPer
    rw [Finset.sum_add_distrib,hA] at h
    linarith only [h,hF]
  have h1 := mul_le_mul_of_nonneg_right hS hH
  have h2 := mul_le_mul_of_nonneg_left hUpper (mul_nonneg hl.le hDen.le)
  have hh : (d*l)^2≤(l*(d-M))*(d*l+(d-1)*M) :=
    hCauchy.trans (h1.trans h2)
  have hR : l*d*(d/(d-M)-1)≤(d-1)*M := by
    have hq : (d*l)^2/(l*(d-M))≤d*l+(d-1)*M :=
      (div_le_iff₀ (mul_pos hl hDen)).mpr (by simpa [mul_comm] using hh)
    have hEq : (d*l)^2/(l*(d-M)) = l*d*(d/(d-M)) := by
      field_simp [hl.ne',hDen.ne'] <;> ring
    rw [hEq] at hq
    nlinarith only [hq]
  have hEq : d/(d-M)-1=M/(d-M) := by field_simp [hDen.ne'] <;> ring
  rw [hEq,← mul_div_assoc] at hR
  have hh := (div_le_iff₀ hDen).mp hR
  have hL : l*d≤(d-1)*(d-M) := by
    apply le_of_mul_le_mul_right _ hM
    calc
      l*d*M ≤ ((d-1)*M)*(d-M) := hh
      _ = _ := by ring
  have hh' : l/(d-1)≤d-l-M := by
    apply (div_le_iff₀ (show 0<d-1 by linarith)).mpr
    nlinarith only [hL]
  linarith only [hh']

#print axioms sparse_rainbow_reciprocal_slot_bound
end
end MatroidBounds
