import Suite.FranklV22YZEarlyHistoryTransport

namespace FranklV22YZEarlyOrientationMomentMove
open Real Set Filter
open scoped Topology BigOperators
open FranklV22YZEarlyHistoryTransport
open FranklV22YZEarlyHingeContrast (L L_deriv L_pos lawContrast)
open FranklV22YZEarlyTangent (A0 A0_derivative)

noncomputable def gate (x : ℝ) := x^2/2-x*(1-x)*L x

theorem gate_deriv {x : ℝ} (hx : x<1) : HasDerivAt gate ((2*x-1)*L x) x := by
  have P := ((hasDerivAt_id x).pow 2).div_const 2
  have Q := ((hasDerivAt_id x).mul ((hasDerivAt_const x (1:ℝ)).sub (hasDerivAt_id x))).mul (L_deriv hx)
  convert P.sub Q using 1
  simp only [id_eq,zero_sub,mul_one,one_mul]
  field_simp [(sub_pos.mpr hx).ne']
  <;> ring

theorem denominator_majorizes_upper_slope (q x : ℝ)
    (hq : q∈Icc (0.6112:ℝ) 0.8524) (hx : x∈Icc (0:ℝ) 1) :
    2*x-1≤(1-q)/(1-q*x)^2 := by
  have q0 : 0<q := by linarith [hq.1]
  have q1 : q<1 := by linarith [hq.2]
  let z := 1-q*x
  have z0 : 0<z := by
    dsimp [z]
    nlinarith [mul_nonneg q0.le (sub_nonneg.mpr hx.2)]
  have C : (2-q)^3 ≤ 27*q*(1-q) := by
    have a : (2-q)^3≤(2-0.6112:ℝ)^3 := pow_le_pow_left₀ (by linarith) (by linarith [hq.1]) _
    have b : (0.8524:ℝ)*(1-0.8524)≤q*(1-q) := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hq.2) (show 0≤q+0.8524-1 by linarith [hq.1])]
    linarith [a,b,show (2-0.6112:ℝ)^3≤27*0.8524*(1-0.8524) by norm_num]
  have E : 0≤(2-q-3*z)^2*(2-q+6*z) :=
    mul_nonneg (sq_nonneg _) (by linarith)
  have D : 27*(2-q-2*z)*z^2 ≤ (2-q)^3 := by
    have B : (2-q)^3-27*(2-q-2*z)*z^2=(2-q-3*z)^2*(2-q+6*z) := by ring
    linarith
  have U : (2*x-1)*z^2≤1-q := by
    apply (mul_le_mul_left (show 0<27*q by positivity)).1
    calc
      _ = 27*(2-q-2*z)*z^2 := by dsimp [z]; ring
      _ ≤ (2-q)^3 := D
      _ ≤ 27*q*(1-q) := C
  exact (le_div_iff₀ (pow_pos z0 _)).2 U

theorem gate_bound_both (q x : ℝ) (hq : q∈Icc (0.6112:ℝ) 0.8524)
    (hx : x∈Ioo (0:ℝ) 1) :
    gate x≤Hn q x ∧ -(1-q)*gate x≤Hn q x := by
  have Q : q∈Ioo (0:ℝ) 1 := ⟨by linarith [hq.1],by linarith [hq.2]⟩
  have G : ContinuousOn gate (Ico (0:ℝ) 1) := fun z hz =>
    (gate_deriv hz.2).continuousAt.continuousWithinAt
  have H : ContinuousOn (Hn q) (Ico (0:ℝ) 1) :=
    (Hn_cont Q).mono (fun z hz=>⟨hz.1,hz.2.le⟩)
  have K (c : ℝ) (hd : ∀ z∈Ioo (0:ℝ) 1, c*((2*z-1)*L z)≤Hnd q z) :
      c*gate x≤Hn q x := by
    have D (z : ℝ) (hz : z∈Ioo (0:ℝ) 1) :
        HasDerivAt (fun u=>Hn q u-c*gate u) (Hnd q z-c*((2*z-1)*L z)) z :=
      (Hn_deriv Q hz).sub ((gate_deriv hz.2).const_mul c)
    have M : MonotoneOn (fun u=>Hn q u-c*gate u) (Ico (0:ℝ) 1) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ico _ _) (H.sub (continuousOn_const.mul G))
      · rw [interior_Ico]
        exact fun z hz=>(D z hz).differentiableAt.differentiableWithinAt
      · rw [interior_Ico]
        intro z hz
        rw [(D z hz).deriv]
        exact sub_nonneg.mpr (hd z hz)
    have B := M (by norm_num : (0:ℝ)∈Ico 0 1) ⟨hx.1.le,hx.2⟩ hx.1.le
    simpa [Hn_zero,gate,sub_nonneg] using B
  constructor
  · simpa only [one_mul] using K 1 (fun z hz=>by
      unfold Hnd
      rw [one_mul,← div_mul_eq_mul_div]
      exact mul_le_mul_of_nonneg_right
        (denominator_majorizes_upper_slope q z hq ⟨hz.1.le,hz.2.le⟩) (L_pos hz).le)
  · apply K (-(1-q))
    intro z hz
    unfold Hnd
    have A : 0<1-q*z := by nlinarith [mul_pos Q.1 (sub_pos.mpr hz.2),Q.2]
    have B : (1-q*z)^2≤1 := by
      have Z : 1-q*z≤1 := by linarith [mul_nonneg Q.1.le hz.1.le]
      simpa using pow_le_pow_left₀ A.le Z 2
    have D : (1-q)≤(1-q)/(1-q*z)^2 := by
      exact (le_div_iff₀ (pow_pos A _)).2 (by nlinarith [mul_le_mul_of_nonneg_left B (sub_nonneg.mpr Q.2.le)])
    rw [← div_mul_eq_mul_div]
    have T : -(1-q)*(2*z-1)≤1-q := by nlinarith [mul_nonneg (sub_nonneg.mpr Q.2.le) hz.1.le]
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_right (T.trans D) (L_pos hz).le

noncomputable def roundDefect (q x : ℝ) :=
  x-q+q^2/L q*(A0 x-A0 q)
noncomputable def roundSlope (q x : ℝ) :=
  q^2/L q-x^2/L x

theorem roundDefect_deriv (q x : ℝ) (hq : q∈Ioo (0:ℝ) 1) (hx : x∈Ioo (0:ℝ) 1) :
    HasDerivAt (roundDefect q) ((-L x/x^2)*roundSlope q x) x := by
  have D := (A0_derivative x hx).sub (hasDerivAt_const x (A0 q))
  convert ((hasDerivAt_id x).sub_const q).add (D.const_mul (q^2/L q)) using 1
  simp only [roundSlope,sub_zero,id_eq]
  rw [show log (1-x) = -L x by simp [L]]
  field_simp [hx.1.ne',(L_pos hq).ne',(L_pos hx).ne',
    mul_ne_zero (pow_ne_zero 2 hx.1.ne') (L_pos hx).ne']
  <;> ring

theorem roundSlope_deriv (q x : ℝ) (hx : x∈Ioo (0:ℝ) 1) :
    HasDerivAt (roundSlope q) (2*gate x/((1-x)*(L x)^2)) x := by
  have C := ((hasDerivAt_id x).pow 2).div (L_deriv hx.2) (L_pos hx).ne'
  convert (hasDerivAt_const x (q^2/L q)).sub C using 1
  simp [gate]
  have H := (sub_pos.mpr hx.2).ne'
  have Z := (L_pos hx).ne'
  field_simp [H,Z,mul_ne_zero H (pow_ne_zero 2 Z)]
  <;> ring

theorem true_moment_defect_open (q β x : ℝ)
    (hq : q∈Ioo (0:ℝ) 1) (hx : x∈Ioo (0:ℝ) 1)
    (hbound : ∀ z∈Ioo (0:ℝ) 1,2*β*gate z≤Hn q z) :
    0≤VP q q x+β*roundDefect q x := by
  let D : ℝ→ℝ := fun z=>VP q q z+β*roundDefect q z
  let G : ℝ→ℝ := fun z=>VP₁ q q z+β*roundSlope q z
  have D1 (z : ℝ) (hz : z∈Ioo (0:ℝ) 1) : HasDerivAt D ((-L z/z^2)*G z) z := by
    convert (VP_deriv q q z hq hq hz).add ((roundDefect_deriv q z hq hz).const_mul β) using 1
    unfold G
    ring
  have G1 (z : ℝ) (hz : z∈Ioo (0:ℝ) 1) :
      HasDerivAt G ((2*β*gate z-Hn q z)/((1-z)*(L z)^2)) z := by
    convert (VP₁_deriv q q z hq hz).add ((roundSlope_deriv q z hz).const_mul β) using 1
    ring
  have Ga : AntitoneOn G (Ioo (0:ℝ) 1) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ioo _ _)
    · exact fun z hz=>(G1 z hz).continuousAt.continuousWithinAt
    · exact fun z hz=>(G1 z (interior_subset hz)).differentiableAt.differentiableWithinAt
    · intro z hz
      have Z : z∈Ioo (0:ℝ) 1 := interior_subset hz
      rw [(G1 z Z).deriv]
      exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hbound z Z))
        (mul_nonneg (sub_nonneg.mpr Z.2.le) (sq_nonneg _))
  have Gz : G q=0 := by simp [G,VP₁,roundSlope]
  have Dz : D q=0 := by simp [D,VP,roundDefect]
  have H : D q≤D x := by
    rcases le_total x q with E|E
    · have A : AntitoneOn D (Icc x q) := by
        apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
        · exact fun z hz => (D1 z ⟨hx.1.trans_le hz.1,hz.2.trans_lt hq.2⟩).continuousAt.continuousWithinAt
        · intro z hz
          have hz' : z∈Icc x q := interior_subset hz
          exact (D1 z ⟨hx.1.trans_le hz'.1,hz'.2.trans_lt hq.2⟩).differentiableAt.differentiableWithinAt
        · intro z hz
          have hz' : z∈Icc x q := interior_subset hz
          have a : z∈Ioo (0:ℝ) 1 := ⟨hx.1.trans_le hz'.1,hz'.2.trans_lt hq.2⟩
          rw [(D1 z a).deriv]
          have P := Ga a hq hz'.2
          rw [Gz] at P
          exact mul_nonpos_of_nonpos_of_nonneg
            (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (L_pos a).le) (sq_nonneg _)) P
      exact A ⟨le_rfl,E⟩ ⟨E,le_rfl⟩ E
    · have A : MonotoneOn D (Icc q x) := by
        apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
        · exact fun z hz => (D1 z ⟨hq.1.trans_le hz.1,hz.2.trans_lt hx.2⟩).continuousAt.continuousWithinAt
        · intro z hz
          have hz' : z∈Icc q x := interior_subset hz
          exact (D1 z ⟨hq.1.trans_le hz'.1,hz'.2.trans_lt hx.2⟩).differentiableAt.differentiableWithinAt
        · intro z hz
          have hz' : z∈Icc q x := interior_subset hz
          have a : z∈Ioo (0:ℝ) 1 := ⟨hq.1.trans_le hz'.1,hz'.2.trans_lt hx.2⟩
          rw [(D1 z a).deriv]
          have P := Ga hq a hz'.1
          rw [Gz] at P
          exact mul_nonneg_of_nonpos_of_nonpos
            (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (L_pos a).le) (sq_nonneg _)) P
      exact A ⟨le_rfl,E⟩ ⟨E,le_rfl⟩ E
  rw [Dz] at H
  exact H


private theorem A0_cont_at (x : ℝ) (nz : x≠0) : ContinuousAt A0 x := by
  unfold A0 FranklV10MaskedConstants.bitEntropy
  have G := FranklV10Coupling.entropyTerm_continuous
  exact ((G.add (G.comp (continuous_const.sub continuous_id))).continuousAt).div continuousAt_id nz

theorem true_moment_defect (q β x : ℝ)
    (hq : q∈Ioo (0:ℝ) 1) (hx : x∈Ioc (0:ℝ) 1)
    (hbound : ∀ z∈Ioo (0:ℝ) 1,2*β*gate z≤Hn q z) :
    0≤VP q q x+β*roundDefect q x := by
  rcases eq_or_lt_of_le hx.2 with rfl|H
  · let S : Set ℝ := Ioo 0 1
    have C : (1:ℝ)∈closure S := by
      dsimp [S]; rw [closure_Ioo (by norm_num : (0:ℝ)≠1)]; exact ⟨by norm_num,le_rfl⟩
    haveI : NeBot (𝓝[S] (1:ℝ)) := mem_closure_iff_nhdsWithin_neBot.mp C
    have A : ContinuousAt (fun z : ℝ=>q*z) 1 := continuousAt_const.mul continuousAt_id
    have P : ContinuousAt A0 ((fun z : ℝ=>q*z) 1) := by simpa using A0_cont_at q hq.1.ne'
    have VPc : ContinuousAt (VP q q) 1 := by
      unfold VP
      exact ((P.comp A).sub continuousAt_const).sub
        (continuousAt_const.mul ((A0_cont_at 1 one_ne_zero).sub continuousAt_const))
    have Rc : ContinuousAt (roundDefect q) 1 := by
      unfold roundDefect
      exact (continuousAt_id.sub continuousAt_const).add
        (continuousAt_const.mul ((A0_cont_at 1 one_ne_zero).sub continuousAt_const))
    apply ge_of_tendsto (x := 𝓝[S] (1:ℝ)) ((VPc.add (continuousAt_const.mul Rc)).continuousWithinAt)
    filter_upwards [self_mem_nhdsWithin (a := (1:ℝ)) (s := S)] with z hz
    exact true_moment_defect_open q β z hq hz hbound
  · exact true_moment_defect_open q β x hq ⟨hx.1,H⟩ hbound

theorem weighted_moment_move {ι : Type*} [Fintype ι] (q β m : ℝ) (w p : ι→ℝ)
    (hq : q∈Ioo (0:ℝ) 1) (hw : ∀ i,0≤w i) (hp : ∀ i,p i∈Icc 0 1)
    (hm : ∑ i,w i*p i=m)
    (hfit : ∑ i,w i*p i*A0 (p i)=m*A0 q)
    (hbound : ∀ z∈Ioo (0:ℝ) 1,2*β*gate z≤Hn q z) :
    0≤lawContrast q m w p+β*((∑ i,w i*(p i)^2)-m*q) := by
  have P (i : ι) : 0≤w i*p i*(VP q q (p i)+β*roundDefect q (p i)) := by
    rcases eq_or_lt_of_le (hp i).1 with E|E
    · rw [← E]; simp
    · exact mul_nonneg (mul_nonneg (hw i) E.le) (true_moment_defect q β (p i) hq ⟨E,(hp i).2⟩ hbound)
  have E := Finset.sum_nonneg (s:=Finset.univ) fun i _=>P i
  have A (i : ι) : w i*p i*(VP q q (p i)+β*roundDefect q (p i))=
      w i*p i*A0 (q*p i)-A0 (q*q)*(w i*p i)+β*(w i*(p i)^2)-β*q*(w i*p i)+
      (β*q^2/L q-L (q*q)/(q*L q))*(w i*p i*A0 (p i)-A0 q*(w i*p i)) := by
    unfold VP roundDefect
    ring
  have C : (∑ i,(w i*p i*A0 (p i)-A0 q*(w i*p i)))=0 := by
    rw [Finset.sum_sub_distrib,← Finset.mul_sum,hm,hfit]
    ring
  simp only [A,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum] at E
  simp only [C,hm,hfit,mul_comm m (A0 q),sub_self,mul_zero,add_zero] at E
  unfold lawContrast
  linear_combination E

theorem original_actual_orientation_moment_moves {ι : Type*} [Fintype ι] (q m : ℝ) (w p : ι→ℝ)
    (hq : q∈Icc (0.6112:ℝ) 0.8524) (hw : ∀ i,0≤w i) (hp : ∀ i,p i∈Icc 0 1)
    (hm : ∑ i,w i*p i=m) (hfit : ∑ i,w i*p i*A0 (p i)=m*A0 q) :
    (1/2:ℝ)*(m*q-(∑ i,w i*(p i)^2))≤lawContrast q m w p ∧
      ((1-q)/2)*((∑ i,w i*(p i)^2)-m*q)≤lawContrast q m w p := by
  have Q : q∈Ioo (0:ℝ) 1 := ⟨by linarith [hq.1],by linarith [hq.2]⟩
  have L := weighted_moment_move q (1/2) m w p Q hw hp hm hfit
    (fun z hz=>by rw [show 2*(1/2:ℝ)=1 by norm_num,one_mul]; exact (gate_bound_both q z hq hz).1)
  have R := weighted_moment_move q (-(1-q)/2) m w p Q hw hp hm hfit
    (fun z hz=>by rw [show 2*(-(1-q)/2)=-(1-q) by ring]; exact (gate_bound_both q z hq hz).2)
  constructor
  · linarith only [L,show (1/2:ℝ)*(m*q-(∑ i,w i*(p i)^2))=
        -(1/2:ℝ)*((∑ i,w i*(p i)^2)-m*q) by ring]
  · linarith only [R,show (-(1-q)/2)*((∑ i,w i*(p i)^2)-m*q)=
        -(((1-q)/2)*((∑ i,w i*(p i)^2)-m*q)) by ring]

end FranklV22YZEarlyOrientationMomentMove
#print axioms FranklV22YZEarlyOrientationMomentMove.original_actual_orientation_moment_moves
#print axioms FranklV22YZEarlyOrientationMomentMove.gate_bound_both
