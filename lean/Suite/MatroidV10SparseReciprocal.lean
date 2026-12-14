import Suite.MatroidBounds
import Suite.MatroidV10RigidityLoads

namespace MatroidBounds
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 0
variable {V : Type} [DecidableEq V]

/-- An explicit finitely weighted reciprocal Cauchy inequality; no
    analytical convexity oracle is needed at the slot-counting step. -/
theorem weighted_reciprocal_cauchy (C : Finset V) (a t : V → ℝ)
    (hC : C.Nonempty) (ha : ∀ v∈C,0<a v) (ht : ∀ v∈C,0<t v) :
    (∑ v ∈ C,a v)^2 ≤ (∑ v ∈ C,a v*t v)*(∑ v ∈ C,a v/t v) := by
  let S := ∑ v ∈ C,a v
  let T := ∑ v ∈ C,a v*t v
  let H := ∑ v ∈ C,a v/t v
  have hT : 0<T := Finset.sum_pos (fun v hv => mul_pos (ha v hv) (ht v hv)) hC
  have hNon : 0≤∑ v ∈ C,(a v/t v)*(S*t v-T)^2 :=
    Finset.sum_nonneg (fun v hv => mul_nonneg (div_nonneg (ha v hv).le (ht v hv).le) (sq_nonneg _))
  have hId : (∑ v ∈ C,(a v/t v)*(S*t v-T)^2)=S^2*T-2*S*T*S+T^2*H := by
    unfold H
    have hh (v : V) (hv : v∈C) :
        (a v/t v)*(S*t v-T)^2=S^2*(a v*t v)-(2*S*T)*a v+T^2*(a v/t v) := by
      field_simp [(ht v hv).ne'] <;> ring
    rw [Finset.sum_congr rfl hh,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,
      ← Finset.mul_sum,← Finset.mul_sum]
  rw [hId] at hNon
  change S^2≤T*H
  apply le_of_mul_le_mul_left _ hT
  nlinarith only [hNon]

/-- The genuine reciprocal slot bound in exact_sparse §6: each retained
    slot combines A-load and F-load at most one, and weighted total slack
    along A is bounded by its stated average missed mass. -/
theorem sparse_reciprocal_slot_bound (C : Finset V) (a f : V → ℝ)
    (d l M missed Bv total : ℝ)
    (hd : 0<d) (hl : 0<l) (hM : 0<M)
    (ha : ∀ v∈C,0<a v) (hf : ∀ v∈C,0≤f v)
    (hCap : ∀ v∈C,a v+f v≤1)
    (hA : ∑ v ∈ C,a v=d*l)
    (hF : ∑ v ∈ C,f v≤d*M)
    (hSlack : ∑ v ∈ C,a v*(1-f v)≤l*(d-M+missed))
    (hTotal : M=total-l-Bv) :
    total≤d+Bv+(1+l/M)*missed := by
  let t (v : V) := 1-f v
  have ht (v : V) (hv : v∈C) : 0<t v := by have h := ha v hv; have hh := hCap v hv; dsimp [t]; linarith
  have hC : C.Nonempty := by
    apply Finset.card_pos.mp
    by_contra! h
    have he : C=∅ := Finset.card_eq_zero.mp (by omega)
    have hx : (0:ℝ)=d*l := by simpa [he] using hA
    exact (ne_of_gt (mul_pos hd hl)) hx.symm
  let H := ∑ v ∈ C,a v/t v
  let T := ∑ v ∈ C,a v*t v
  have hT : 0<T := Finset.sum_pos (fun v hv => mul_pos (ha v hv) (ht v hv)) hC
  have hH : 0≤H := Finset.sum_nonneg (fun v hv => div_nonneg (ha v hv).le (ht v hv).le)
  have hCauchy := weighted_reciprocal_cauchy C a t hC ha ht
  rw [hA] at hCauchy
  change (d*l)^2≤T*H at hCauchy
  have hS : T≤l*(d-M+missed) := hSlack
  have hDen : 0<d-M+missed := by
    apply lt_of_mul_lt_mul_left _ hl.le
    simpa using hT.trans_le hS
  have hPer (v : V) (hv : v∈C) : a v/t v≤a v+f v := by
    apply (div_le_iff₀ (ht v hv)).mpr
    have h0 := hf v hv
    have h := mul_le_mul_of_nonneg_right (hCap v hv) h0
    dsimp [t]
    nlinarith only [h]
  have hUpper : H≤d*l+d*M := by
    have h := Finset.sum_le_sum (s := C) hPer
    rw [Finset.sum_add_distrib,hA] at h
    linarith only [h,hF]
  have h1 := mul_le_mul_of_nonneg_right hS hH
  have h2 := mul_le_mul_of_nonneg_left hUpper (mul_nonneg hl.le hDen.le)
  have hh : (d*l)^2≤(l*(d-M+missed))*(d*l+d*M) :=
    hCauchy.trans (h1.trans h2)
  have hR : l*d*(d/(d-M+missed)-1)≤d*M := by
    have hq : (d*l)^2/(l*(d-M+missed))≤d*l+d*M :=
      (div_le_iff₀ (mul_pos hl hDen)).mpr (by simpa [mul_comm] using hh)
    have hEq : (d*l)^2/(l*(d-M+missed)) = l*d*(d/(d-M+missed)) := by
      field_simp [hl.ne',hDen.ne'] <;> ring
    rw [hEq] at hq
    nlinarith only [hq]
  exact reciprocal_rearrange d l M missed Bv total hd hl hM hDen hTotal hR

#print axioms weighted_reciprocal_cauchy
#print axioms sparse_reciprocal_slot_bound
end
end MatroidBounds
