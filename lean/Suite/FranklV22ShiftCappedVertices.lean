import Suite.FranklV22ShiftVertexSupport
namespace FranklV22ShiftCappedVertices
open Finset Set FranklV22ShiftVertexPerturb FranklV22ShiftVertexSupport
variable {J C : Type*} [Fintype J] [Fintype C]

def capped (a : C→J→ℝ) (b : C→ℝ) (E : J→ℝ) (η : ℝ) : Set (J→ℝ) :=
  slice a b ∩ {p | η≤∑ i,p i*E i}

/-- Exact vertex count bounds with an entropy floor: at most one extra
point, and only at tight entropy. -/
theorem capped_vertex_support {a : C→J→ℝ} {b : C→ℝ} {E p : J→ℝ} {η : ℝ}
    (hp : p∈(capped a b E η).extremePoints ℝ) :
    (univ.filter (fun i => 0<p i)).card≤Fintype.card C+1 ∧
    (η<(∑ i,p i*E i) → (univ.filter (fun i => 0<p i)).card≤Fintype.card C) := by
  classical
  have hp' := mem_extremePoints_iff_left.mp hp
  constructor
  · let a' : Option C→J→ℝ := fun o => o.elim E a
    let b' : Option C→ℝ := fun o => o.elim (∑ i,p i*E i) b
    have hsub : slice a' b' ⊆ capped a b E η := by
      intro q hq
      refine ⟨⟨hq.1,fun c => hq.2 (some c)⟩,?_⟩
      have h := hq.2 none
      change (∑ i,q i*E i)=(∑ i,p i*E i) at h
      change η≤∑ i,q i*E i
      rw [h]
      exact hp'.1.2
    have hp'' : p∈slice a' b' := by
      refine ⟨hp'.1.1.1,?_⟩
      intro c
      cases c
      · rfl
      · exact hp'.1.1.2 _
    have he : p∈(slice a' b').extremePoints ℝ :=
      mem_extremePoints_iff_left.mpr ⟨hp'',fun u hu v hv hseg => hp'.2 u (hsub hu) v (hsub hv) hseg⟩
    simpa using affine_extreme_support he
  · intro hslack
    by_contra hc
    obtain ⟨d,hd,hn,hs⟩ := nonzero_null_on_support a p (lt_of_not_ge hc)
    obtain ⟨t₀,ht₀,htp₀⟩ := small_perturbation p d hp'.1.1.1 hn hd
    let D := ∑ i,d i*E i
    let B := (∑ i,p i*E i)-η
    let t := min t₀ (B/(1+|D|))
    have hB : 0<B := sub_pos.mpr hslack
    have ht : 0<t := lt_min ht₀ (div_pos hB (by positivity))
    have htp (i : J) : t*|d i|≤p i :=
      (mul_le_mul_of_nonneg_right (min_le_left ..) (abs_nonneg _)).trans (htp₀ i)
    have htB : t*|D|≤B := by
      have hh := (le_div_iff₀ (show 0<1+|D| by positivity)).mp
        (show t≤B/(1+|D|) from min_le_right ..)
      linarith only [hh,ht.le]
    let u : J→ℝ := fun i => p i+t*d i
    let v : J→ℝ := fun i => p i-t*d i
    have hu : u∈capped a b E η := by
      refine ⟨⟨fun i => ?_,fun c => ?_⟩,?_⟩
      · have h := mul_le_mul_of_nonneg_left (neg_abs_le (d i)) ht.le
        change 0≤p i+t*d i
        linarith [htp i]
      · simp only [u,add_mul,sum_add_distrib,mul_assoc,←mul_sum,hs,mul_zero,add_zero]
        exact hp'.1.1.2 c
      · change η≤∑ i,(p i+t*d i)*E i
        simp only [add_mul,sum_add_distrib,mul_assoc,←mul_sum]
        change η≤(∑ i,p i*E i)+t*D
        have h := mul_le_mul_of_nonneg_left (neg_abs_le D) ht.le
        have h₁ : η≤(∑ i,p i*E i)-t*|D| := by
          have h₁' := sub_le_sub_left htB (∑ i,p i*E i)
          simpa only [B,sub_sub_cancel] using h₁'
        rw [mul_neg] at h
        exact h₁.trans (by simpa only [sub_eq_add_neg] using add_le_add_left h (∑ i,p i*E i))
    have hv : v∈capped a b E η := by
      refine ⟨⟨fun i => ?_,fun c => ?_⟩,?_⟩
      · exact sub_nonneg.mpr ((mul_le_mul_of_nonneg_left (le_abs_self (d i)) ht.le).trans (htp i))
      · simp only [v,sub_mul,sum_sub_distrib,mul_assoc,←mul_sum,hs,mul_zero,sub_zero]
        exact hp'.1.1.2 c
      · change η≤∑ i,(p i-t*d i)*E i
        simp only [sub_mul,sum_sub_distrib,mul_assoc,←mul_sum]
        change η≤(∑ i,p i*E i)-t*D
        have h := mul_le_mul_of_nonneg_left (le_abs_self D) ht.le
        have h₁ : η≤(∑ i,p i*E i)-t*|D| := by
          have h₁' := sub_le_sub_left htB (∑ i,p i*E i)
          simpa only [B,sub_sub_cancel] using h₁'
        exact h₁.trans (sub_le_sub_left h (∑ i,p i*E i))
    have hseg : p∈openSegment ℝ u v := by
      refine ⟨1/2,1/2,by norm_num,by norm_num,by norm_num,?_⟩
      ext i
      change (1/2:ℝ)*(p i+t*d i)+(1/2:ℝ)*(p i-t*d i)=p i
      ring
    have he := hp'.2 u hu v hv hseg
    apply hd
    ext i
    have hf := congr_fun he i
    change p i+t*d i=p i at hf
    change d i=0
    exact (mul_eq_zero.mp (show t*d i=0 by linarith only [hf])).resolve_left ht.ne'

end FranklV22ShiftCappedVertices
#print axioms FranklV22ShiftCappedVertices.capped_vertex_support
